import Examples.Falcon512EntryRefine

/-!
# Falcon-512: the on-chain verifier implies the spec

`verifyCore` is the body of `Examples.Falcon512Verify.entrypoint` after its account and
instruction-layout checks. `verifyCore_sound` proves that when it succeeds, the pure spec
`LeanSVM.Falcon512.verify` accepts the public key, message and signature bytes it read.
`entrypoint_sound` carries this to the whole entrypoint.

This is the soundness direction: the program accepts only what the spec accepts. The converse
and the combined `entrypoint_iff` are in `Examples/Falcon512Complete.lean`.
-/

namespace Examples.Falcon512EndToEnd
open LeanSVM LeanSVM.Verify Examples.Falcon512Verify Examples.Falcon512Refine Examples.Falcon512KeccakRefine
  Examples.Falcon512ShakeRefine Examples.Falcon512SqueezeRefine Examples.Falcon512EntryRefine

set_option maxRecDepth 8000

theorem bind_inv {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s s' : SvmState) (r : β)
    (h : (m >>= f) s = .ok r s') : ∃ a s1, m s = .ok a s1 ∧ f a s1 = .ok r s' := by
  have h' : SolanaM.bind m f s = .ok r s' := h
  unfold SolanaM.bind at h'
  rcases hm : m s with ⟨a, s1⟩ | ⟨c, s1⟩
  · rw [hm] at h'; exact ⟨a, s1, rfl, h'⟩
  · rw [hm] at h'; cases h'

theorem require_inv (c : Bool) (e : UInt64) (s s' : SvmState) (r : Unit)
    (h : SolanaM.require c e s = .ok r s') : c = true ∧ s' = s := by
  unfold SolanaM.require at h
  cases c
  · cases h
  · exact ⟨rfl, ((SvmStep.ok.inj h).2).symm⟩

theorem decodePk_frame (scr pk : UInt64) (hF : Fits scr H_OFF) :
    ∀ F (i : UInt64), 512 - i.toNat = F → i.toNat ≤ 512 →
    ∀ (s : SvmState) (r : Unit) (s' : SvmState),
      decodePk scr pk i s = .ok r s' → Out s s' scr H_OFF 4096 := by
  intro F
  induction F with
  | zero =>
    intro i hF0 hi s r s' h
    have hige : ¬ i < N := by rw [UInt64.lt_iff_toNat_lt]; show ¬ _ < 512; omega
    rw [decodePk.eq_1] at h
    simp only [hige, ite_false] at h
    have h2 : SvmStep.ok () s = SvmStep.ok r s' := h
    have hs' : s' = s := (SvmStep.ok.inj h2).2.symm
    subst hs'; exact Out_refl _ _ _ _
  | succ F ih =>
    intro i hF0 hi s r s' h
    have hilt : i < N := by rw [UInt64.lt_iff_toNat_lt]; show _ < 512; omega
    have hi512 : i.toNat < 512 := UInt64.lt_iff_toNat_lt.mp hilt
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [decodePk.eq_1] at h
    simp only [hilt, ite_true] at h
    obtain ⟨b0, t1, e1, h⟩ := bind_inv _ _ _ _ _ h
    obtain ⟨b1, t2, e2, h⟩ := bind_inv _ _ _ _ _ h
    have q1 : t1 = s := ((SvmStep.ok.inj e1).2).symm
    have q2 : t2 = t1 := ((SvmStep.ok.inj e2).2).symm
    have key : ∀ (v : UInt64) (t : SvmState), Out s t scr H_OFF 4096 →
        (do SolanaM.require (decide (v < Q)) E_PK; stw scr H_OFF i v; decodePk scr pk (i + 1)) t =
          .ok r s' → Out s s' scr H_OFF 4096 := by
      intro v t ht h
      obtain ⟨u, t4, e4, h⟩ := bind_inv _ _ _ _ _ h
      obtain ⟨u2, t5, e5, h⟩ := bind_inv _ _ _ _ _ h
      have q4 := (require_inv _ _ _ _ _ e4).2
      have hw : stw scr H_OFF i v t4 = .ok () (t4.writeU64 (ia scr H_OFF (UInt64.ofNat i.toNat)) v) := by
        show SvmStep.ok () (t4.writeU64 (scr + (H_OFF + i * 8)) v) = _
        rw [ia_eq, ← lvl_ofNat i]
      rw [hw] at e5
      have q5 : t5 = t4.writeU64 (ia scr H_OFF (UInt64.ofNat i.toNat)) v := ((SvmStep.ok.inj e5).2).symm
      subst q4 q5
      exact Out_trans _ _ _ _ _ _ ht (Out_trans _ _ _ _ _ _ (wr_Out _ scr H_OFF hF _ hi512 v)
        (ih (i + 1) (by omega) (by omega) _ r s' h))
    subst q1 q2
    split at h
    · exact key _ _ (Out_refl _ _ _ _) h
    · obtain ⟨b2, t6, e6, h⟩ := bind_inv _ _ _ _ _ h
      have : t6 = _ := ((SvmStep.ok.inj e6).2).symm
      subst this
      exact key _ _ (Out_refl _ _ _ _) h

theorem ofNat_add' (p : UInt64) (a b : Nat) : p + UInt64.ofNat (a + b) = p + UInt64.ofNat a + UInt64.ofNat b := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp

theorem bytesAt_cons (s : SvmState) (p : UInt64) (k : Nat) :
    bytesAt s p (k + 1) = s.mem p :: bytesAt s (p + 1) k := by
  unfold bytesAt
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left; intro i _
    simp only [Function.comp]
    congr 1; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp; omega

theorem bytesAt_take (s : SvmState) (p : UInt64) (n k : Nat) (hk : k ≤ n) :
    (bytesAt s p n).take k = bytesAt s p k := by
  unfold bytesAt; rw [← List.map_take, List.take_range, Nat.min_eq_left hk]

theorem bytesAt_drop (s : SvmState) : ∀ (k : Nat) (p : UInt64) (n : Nat), k ≤ n →
    (bytesAt s p n).drop k = bytesAt s (p + UInt64.ofNat k) (n - k) := by
  intro k; induction k with
  | zero => intro p n _; simp
  | succ k ih =>
    intro p n hk
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [bytesAt_cons, List.drop_succ_cons, ih _ _ (by omega), show n' + 1 - (k + 1) = n' - k by omega]
    congr 1; rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp; simp; omega

theorem decodeCoeffs_length : ∀ (k : Nat) (bits : List Bool) (cs : List Int) (rest : List Bool),
    Falcon512.decodeCoeffs k bits = some (cs, rest) → cs.length = k := by
  intro k; induction k with
  | zero => intro bits cs rest h; simp [Falcon512.decodeCoeffs] at h; rw [h.1]; rfl
  | succ k ih =>
    intro bits cs rest h
    simp only [Falcon512.decodeCoeffs] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c r1 _ cs' r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, ih _ _ _ h2]

theorem decodeS2_size (body : List UInt8) (padded : Bool) (arr : Array Int)
    (h : Falcon512.decodeS2 body padded = some arr) : arr.size = 512 := by
  unfold Falcon512.decodeS2 at h
  split at h
  · cases h
  · rename_i s2 rest h2
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.some.injEq] at h
        rw [← h, List.size_toArray, decodeCoeffs_length _ _ _ _ h2]; rfl

theorem blockSamples_lt : ∀ (l : List UInt8), ∀ x ∈ Falcon512.blockSamples l, x < 12289 := by
  intro l
  induction l using Falcon512.blockSamples.induct with
  | case1 b0 b1 rest w hw ih =>
    intro x hx
    rw [Falcon512.blockSamples, if_pos hw] at hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact Nat.mod_lt _ (by decide)
    · exact ih x h
  | case2 b0 b1 rest w hw ih =>
    intro x hx
    rw [Falcon512.blockSamples, if_neg hw] at hx
    exact ih x hx
  | case3 l hl => intro x hx; unfold Falcon512.blockSamples at hx; split at hx <;> simp_all

theorem hashToPointLoop_lt : ∀ (m : Nat) (st : Keccak256.State) (acc : List Nat) (arr : Array Nat),
    (∀ x ∈ acc, x < 12289) → Falcon512.hashToPointLoop st acc m = some arr →
    arr.size = 512 ∧ ∀ i, i < 512 → arr[i]! < 12289 := by
  intro m; induction m with
  | zero => intro st acc arr _ h; simp [Falcon512.hashToPointLoop] at h
  | succ m ih =>
    intro st acc arr hacc h
    simp only [Falcon512.hashToPointLoop] at h
    have hall : ∀ x ∈ acc ++ Falcon512.blockSamples (Shake256.rateBytes st), x < 12289 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h1
      · exact hacc x h1
      · exact blockSamples_lt _ x h1
    split at h
    · rename_i hge
      simp only [Option.some.injEq] at h
      have hn : Falcon512.n = 512 := rfl
      rw [hn] at hge h
      subst h
      refine ⟨by simp only [List.size_toArray, List.length_take]; omega, fun i hi => ?_⟩
      rw [take_toArray_get _ i hi hge]
      rw [getElem!_pos _ i (by omega)]
      exact hall _ (List.getElem_mem _)
    · exact ih _ _ arr hall h

theorem sqNorm_sumsq (l : List Int) : Falcon512.sqNorm l = Examples.Falcon512SigRefine.sumsq l := by
  unfold Falcon512.sqNorm Examples.Falcon512SigRefine.sumsq
  have hf := foldl_add_eq (fun x : Int => (x * x).toNat) l 0
  rw [hf, Nat.zero_add]
  congr 1; apply List.map_congr_left; intro x _
  rw [← Int.natAbs_mul_self, Int.toNat_natCast]

theorem decodeCoeffs_range : ∀ (k : Nat) (bits : List Bool) (cs : List Int) (rest : List Bool),
    Falcon512.decodeCoeffs k bits = some (cs, rest) → ∀ c ∈ cs, -2047 ≤ c ∧ c ≤ 2047 := by
  intro k; induction k with
  | zero => intro bits cs rest h; simp [Falcon512.decodeCoeffs] at h; rw [h.1]; simp
  | succ k ih =>
    intro bits cs rest h
    simp only [Falcon512.decodeCoeffs] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i c rr h1 _ cs' r2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro x hx
        rcases List.mem_cons.mp hx with e | e
        · rw [e]; exact Falcon512.decodeCoeff_range _ _ _ h1
        · exact ih _ _ _ h2 x e

theorem decodeS2_range (body : List UInt8) (padded : Bool) (arr : Array Int)
    (h : Falcon512.decodeS2 body padded = some arr) : ∀ c ∈ arr.toList, -2047 ≤ c ∧ c ≤ 2047 := by
  unfold Falcon512.decodeS2 at h
  split at h
  · cases h
  · rename_i s2 rest h2
    split at h
    · cases h
    · split at h
      · cases h
      · simp only [Option.some.injEq] at h
        rw [← h]; simpa using decodeCoeffs_range _ _ _ _ h2

theorem sumsq_le (l : List Int) (h : ∀ c ∈ l, -2047 ≤ c ∧ c ≤ 2047) :
    Examples.Falcon512SigRefine.sumsq l ≤ l.length * (2047 * 2047) := by
  induction l with
  | nil => simp [Examples.Falcon512SigRefine.sumsq]
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    unfold Examples.Falcon512SigRefine.sumsq at this ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have : x.natAbs ≤ 2047 := by omega
    have := Nat.mul_le_mul this this
    omega

theorem sqNorm_center_le (g : Nat → Int) (hg : ∀ k, k < 512 → (g k * g k).toNat ≤ 6144 * 6144) :
    Falcon512.sqNorm ((List.range 512).map g) ≤ 512 * (6144 * 6144) := by
  rw [sqNorm_eq]; exact normSum_le _ _ hg 512 0 rfl

/-- `s'` agrees with `s` outside the scratch block. -/
def Sc (s s' : SvmState) (scr : UInt64) : Prop :=
  ∀ y, (y.toNat < scr.toNat ∨ scr.toNat + 27904 ≤ y.toNat) → s'.mem y = s.mem y

theorem Sc_trans (s1 s2 s3 : SvmState) (scr : UInt64) (h1 : Sc s1 s2 scr) (h2 : Sc s2 s3 scr) :
    Sc s1 s3 scr := fun y hy => (h2 y hy).trans (h1 y hy)

theorem Sc_of_Out (s s' : SvmState) (scr base : UInt64) (l : Nat) (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hb : base.toNat + l ≤ 27904) (hb' : base.toNat < 27904) (h : Out s s' scr base l) : Sc s s' scr := by
  intro y hy; apply h; unfold inSpanNat
  have : (scr + base).toNat = scr.toNat + base.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [this]; omega

theorem Sc_bytes (s s' : SvmState) (scr p : UInt64) (n : Nat) (h : Sc s s' scr)
    (hp : p.toNat + n < 2 ^ 64) (hd : p.toNat + n ≤ scr.toNat ∨ scr.toNat + 27904 ≤ p.toNat) :
    bytesAt s' p n = bytesAt s p n := by
  unfold bytesAt; apply List.map_congr_left; intro i hi
  rw [List.mem_range] at hi
  apply h
  rw [addN _ _ (by omega)]; omega

open LeanSVM.Falcon512 in
theorem verify_of (hdr sh : UInt8) (body rest msg : List UInt8) (arr : Array Int) (carr : Array Nat)
    (hh : hdr = 0x09) (hb : body.length = 896) (hall : (pkFields body).all (· < q) = true)
    (hs : sh = 0x39) (hr : 40 ≤ rest.length)
    (hdec : decodeS2 (rest.drop 40) (rest.length + 1 == 666) = some arr)
    (hc : hashToPointLoop (LeanSVM.Shake256.absorb (rest.take 40 ++ msg)) [] 1024 = some carr)
    (hn : sqNorm ((List.range 512).map fun i => center (modq (((carr[i]! : Nat) : Int) -
        (((mulNtt (arr.map modq) (pkFields body).toArray)[i]! : Nat) : Int)))) + sqNorm arr.toList ≤ sigBound) :
    verify (hdr :: body) msg (sh :: rest) = true := by
  subst hh hs
  have h1 : decodePk (0x09 :: body) = some (pkFields body).toArray := by
    simp [LeanSVM.Falcon512.decodePk, pkHeader, hb, hall]
  have h2 : decodeSig (0x39 :: rest) = some (rest.take 40, arr) := by
    simp only [LeanSVM.Falcon512.decodeSig, sigHeader, nonceLen, paddedSigLen, List.length_cons]
    have : ¬ rest.length < 40 := by omega
    have e : (rest.length + 1 == 666) = (rest.length == 665) := by simp
    rw [e] at hdec
    simp [this, hdec]
  unfold verify verifyWith
  rw [h1, h2]
  simp only [hashToPoint]
  rw [hc]
  exact decide_eq_true hn

theorem A_keep (s s' : SvmState) (scr base : UInt64) (hF : Fits scr base) (n : Nat) (hn : n < 512)
    (h : ∀ x : UInt64, scr.toNat + base.toNat + 8 * n ≤ x.toNat → x.toNat < scr.toNat + base.toNat + 8 * n + 8 →
      s'.mem x = s.mem x) : A s' scr base n = A s scr base n := by
  apply Examples.Falcon512SigRefine.A_eq_of_mem _ _ _ _ hF n hn
  intro x hx; unfold inSpan at hx
  rw [ia_toNat scr base hF n hn] at hx
  exact h x hx.1 (by have : (8 : UInt64).toNat = 8 := rfl; omega)

theorem modq_lt' (x : Int) : LeanSVM.Falcon512.modq x < 12289 := by
  simp only [LeanSVM.Falcon512.modq, LeanSVM.Falcon512.q]; omega

/-- The entrypoint after its account and instruction-layout checks: decode the key, decode the
    signature, HashToPoint, the NTT product and the norm check. -/
def verifyCore (scr pk sig sigLen msgLen : UInt64) : SolanaM Unit := do
  storeU64 scr (META_OFF + RESULT) 0
  let pkHdr ← loadU8 pk 0
  SolanaM.require (pkHdr == 0x09) E_PK
  decodePk scr (pk + 1) 0
  let sigHdr ← loadU8 sig 0
  SolanaM.require (sigHdr == 0x39) E_SIG
  Examples.Falcon512SigRefine.sigPhase scr (sig + 41) ((sigLen - 41) * 8) (sigLen == 666)
  hashPhase scr sig sigLen msgLen
  arithPhase scr
  let n1 ← loadU64 scr (META_OFF + M_ACC)
  let n2 ← loadU64 scr (META_OFF + M_NS2)
  SolanaM.require (n1 + n2 ≤ BOUND) E_NORM
  storeU64 scr (META_OFF + RESULT) 1

set_option maxHeartbeats 4000000 in
/-- **`verifyCore` implies the spec.** If the core succeeds, `Falcon512.verify` accepts the
    key, message and signature bytes it read. -/
theorem verifyCore_sound (scr pk sig sigLen msgLen : UInt64) (s s' : SvmState)
    (hm : scr.toNat + 27904 ≤ 2 ^ 64)
    (hpk : pk.toNat + 897 < 2 ^ 64) (hpkd : pk.toNat + 897 ≤ scr.toNat ∨ scr.toNat + 27904 ≤ pk.toNat)
    (hsl : 41 ≤ sigLen.toNat) (hsl2 : sigLen.toNat < 65536) (hml : msgLen.toNat + 40 ≤ 2048)
    (hsig : sig.toNat + sigLen.toNat + msgLen.toNat < 2 ^ 64)
    (hsd : sig.toNat + sigLen.toNat + msgLen.toNat ≤ scr.toNat ∨ scr.toNat + 27904 ≤ sig.toNat)
    (h : verifyCore scr pk sig sigLen msgLen s = .ok () s') :
    Falcon512.verify (bytesAt s pk 897) (bytesAt s (sig + sigLen) msgLen.toNat)
      (bytesAt s sig sigLen.toNat) = true := by
  have hFH : Fits scr H_OFF := by unfold Fits; show scr.toNat + 0 + 4096 ≤ _; omega
  have hFC : Fits scr C_OFF := by unfold Fits; show scr.toNat + 8192 + 4096 ≤ _; omega
  unfold verifyCore at h
  -- 1. RESULT := 0
  obtain ⟨_, s1, e1, k1⟩ := bind_inv _ _ _ _ _ h
  have hs1 : s1 = s.writeU64 (scr + (META_OFF + RESULT)) 0 := ((SvmStep.ok.inj e1).2).symm
  have hR8 : (scr + (META_OFF + RESULT)).toNat + 8 ≤ 2 ^ 64 := by
    have h0 : (META_OFF + RESULT).toNat = 21544 := rfl
    rw [UInt64.toNat_add, h0, Nat.mod_eq_of_lt (by omega)]; omega
  have c1 : Sc s s1 scr := by
    rw [hs1]; exact Sc_of_Out _ _ scr _ 8 hm (by decide) (by decide) (wr8_Out s scr _ 0 hR8)
  -- 2. public-key header
  obtain ⟨pkHdr, s2, e2, k2⟩ := bind_inv _ _ _ _ _ k1
  have hs2 : s2 = s1 := ((SvmStep.ok.inj e2).2).symm
  have hpkh : pkHdr = s1.mem (pk + 0) := ((SvmStep.ok.inj e2).1).symm
  obtain ⟨_, s3, e3, k3⟩ := bind_inv _ _ _ _ _ k2
  obtain ⟨hpk9, hs3⟩ := require_inv _ _ _ _ _ e3
  have c3 : Sc s s3 scr := by rw [hs3, hs2]; exact c1
  -- address facts
  have ePk1 : (pk + 1).toNat = pk.toNat + 1 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show pk.toNat + 1 < _; omega)
  have eS41 : (sig + 41).toNat = sig.toNat + 41 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show sig.toNat + 41 < _; omega)
  have eH : (scr + H_OFF).toNat = scr.toNat := by
    rw [UInt64.toNat_add]; show (scr.toNat + 0) % _ = _; rw [Nat.add_zero]; exact Nat.mod_eq_of_lt (by omega)
  -- 3. public key
  generalize hbody : bytesAt s (pk + 1) 896 = body
  have hbl : body.length = 896 := by rw [← hbody, bytesAt_length]
  have hmem : Examples.Falcon512DecodeRefine.BodyMem s3 (pk + 1) body := by
    intro j hj
    rw [← hbody, bytesAt_get _ _ _ _ hj]
    show s3.mem _ = _
    apply c3; rw [addN _ _ (by omega), ePk1]; omega
  obtain ⟨_, s4, e4, k4⟩ := bind_inv _ _ _ _ _ k3
  obtain ⟨hall, hHv⟩ := (Examples.Falcon512DecodeRefine.decodePk_refines scr (pk + 1) body hFH hbl
    (by rw [ePk1]; omega) (by rw [eH, ePk1]; omega) s3 hmem).1 _ s4 e4
  have o4 := decodePk_frame scr (pk + 1) hFH _ 0 rfl (by simp) s3 _ s4 e4
  have c4 : Sc s s4 scr := Sc_trans _ _ _ _ c3 (Sc_of_Out _ _ scr H_OFF 4096 hm (by decide) (by decide) o4)
  -- 4. signature header
  obtain ⟨sigHdr, s5, e5, k5⟩ := bind_inv _ _ _ _ _ k4
  have hs5 : s5 = s4 := ((SvmStep.ok.inj e5).2).symm
  have hsgh : sigHdr = s4.mem (sig + 0) := ((SvmStep.ok.inj e5).1).symm
  obtain ⟨_, s6, e6, k6⟩ := bind_inv _ _ _ _ _ k5
  obtain ⟨hsg39, hs6⟩ := require_inv _ _ _ _ _ e6
  have c6 : Sc s s6 scr := by rw [hs6, hs5]; exact c4
  -- 5. signature body
  generalize hsb : bytesAt s (sig + 41) (sigLen.toNat - 41) = sbody
  have hsbl : sbody.length = sigLen.toNat - 41 := by rw [← hsb, bytesAt_length]
  have hsmem : Examples.Falcon512SigRefine.SigMem s6 (sig + 41) sbody := by
    intro j hj
    rw [hsbl] at hj
    rw [← hsb, bytesAt_get _ _ _ _ hj]
    show s6.mem _ = _
    apply c6; rw [addN _ _ (by omega), eS41]; omega
  have htb : ((sigLen - 41) * 8).toNat = 8 * sbody.length := by
    rw [hsbl, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact hsl)]
    show ((sigLen.toNat - 41) * 8) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨_, s7, e7, k7⟩ := bind_inv _ _ _ _ _ k6
  obtain ⟨arr, hdec, hS7, hNS7, hfr7⟩ := (Examples.Falcon512SigRefine.sigPhase_refines scr (sig + 41)
    ((sigLen - 41) * 8) sbody (sigLen == 666) htb (by omega) hm (by rw [eS41]; omega)
    (by rw [eS41]; omega) s6 hsmem).1 _ s7 e7
  have h4096 : (4096 : UInt64).toNat = 4096 := rfl
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have eS2 : (scr + S2_OFF).toNat = scr.toNat + 4096 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 4096 < _; omega)
  have eMP : (scr + (META_OFF + M_P)).toNat = scr.toNat + 21504 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show scr.toNat + 21504 < _; omega)
  have c7 : Sc s s7 scr := by
    refine Sc_trans _ _ _ _ c6 (fun y hy => hfr7 y ?_ ?_)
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
  have hSPk : ∀ x : UInt64, (x.toNat < scr.toNat + 4096) → s7.mem x = s6.mem x := by
    intro x hx; refine hfr7 x ?_ ?_
    · intro hc; unfold inSpan at hc; rw [eS2, h4096] at hc; omega
    · intro hc; unfold inSpan at hc; rw [eMP, h24] at hc; omega
  -- 6. HashToPoint
  have hpre : bytesAt s7 (sig + 1) 40 ++ bytesAt s7 (sig + sigLen) msgLen.toNat
      = bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat := by
    have a1 := Sc_bytes _ _ scr (sig + 1) 40 c7 (by rw [eSig1]; omega) (by rw [eSig1]; omega)
    have a2 := Sc_bytes _ _ scr (sig + sigLen) msgLen.toNat c7 (by rw [eSL]; omega) (by rw [eSL]; omega)
    rw [a1, a2]
  obtain ⟨_, s8, e8, k8⟩ := bind_inv _ _ _ _ _ k7
  obtain ⟨hp1, hp2⟩ := hashPhase_spec scr sig sigLen msgLen s7 hm hml hsl hsig hsd
  rw [hpre] at hp1 hp2
  cases hloop : Falcon512.hashToPointLoop
      (LeanSVM.Shake256.absorb (bytesAt s (sig + 1) 40 ++ bytesAt s (sig + sigLen) msgLen.toNat)) [] 64 with
  | none =>
    obtain ⟨c, s', he⟩ := hp2 hloop
    rw [he] at e8; cases e8
  | some carr =>
  obtain ⟨h1024, s8', he, hC, hHF⟩ := hp1 carr hloop
  rw [he] at e8
  have hs8 : s8 = s8' := ((SvmStep.ok.inj e8).2).symm
  rw [← hs8] at hC hHF
  obtain ⟨hcs, hclt⟩ := hashToPointLoop_lt 1024 _ [] carr (by simp) h1024
  -- 7. arithmetic
  obtain ⟨_, s9, e9, k9⟩ := bind_inv _ _ _ _ _ k8
  have hHv8 : ∀ n, n < 512 → A s8 scr H_OFF n = (Falcon512.pkFields body)[n]! := by
    intro n hn
    rw [A_keep s7 s8 scr H_OFF hFH n hn (fun x h1 h2 => hHFk _ _ hHF x (by
          left; have : H_OFF.toNat = 0 := rfl; omega)),
        A_keep s6 s7 scr H_OFF hFH n hn (fun x h1 h2 => hSPk x (by
          have : H_OFF.toNat = 0 := rfl; omega)), hs6, hs5]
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
  obtain ⟨n1, s10, e10, k10⟩ := bind_inv _ _ _ _ _ k9
  have hs10 : s10 = s9 := ((SvmStep.ok.inj e10).2).symm
  have hn1 : n1 = s9.readU64 (scr + (META_OFF + M_ACC)) := ((SvmStep.ok.inj e10).1).symm
  obtain ⟨n2, s11, e11, k11⟩ := bind_inv _ _ _ _ _ k10
  have hn2 : n2 = s10.readU64 (scr + (META_OFF + M_NS2)) := ((SvmStep.ok.inj e11).1).symm
  obtain ⟨_, s12, e12, k12⟩ := bind_inv _ _ _ _ _ k11
  obtain ⟨hnb, _⟩ := require_inv _ _ _ _ _ e12
  have hn2v : n2.toNat = Examples.Falcon512SigRefine.sumsq arr.toList := by
    rw [hn2, hs10, ← hNS7]
    have r1 : s9.readU64 (scr + (META_OFF + M_NS2)) = s8.readU64 (scr + (META_OFF + M_NS2)) :=
      readU64_eq_of_memEqRange (by rw [eNS]; omega) (fun x hx => by
        unfold inSpan at hx; rw [eNS] at hx; have : (8 : UInt64).toNat = 8 := rfl
        exact hTFk _ _ hT x (by omega))
    have r2 : s8.readU64 (scr + (META_OFF + M_NS2)) = s7.readU64 (scr + (META_OFF + M_NS2)) :=
      readU64_eq_of_memEqRange (by rw [eNS]; omega) (fun x hx => by
        unfold inSpan at hx; rw [eNS] at hx; have : (8 : UInt64).toNat = 8 := rfl
        exact hHFk _ _ hHF x (by omega))
    rw [r1, r2]
  have hn1v : n1.toNat = Falcon512.sqNorm ((List.range 512).map fun i =>
      Falcon512.center (Falcon512.modq ((A s8 scr C_OFF i : Int) -
        ((Falcon512.mulNtt (arr.map Falcon512.modq) (Falcon512.pkFields body).toArray)[i]! : Int)))) := by
    rw [hn1]; exact hacc
  have hb1 : n1.toNat ≤ 512 * (6144 * 6144) := by
    rw [hn1v]; apply sqNorm_center_le; intro k _
    exact Falcon512.center_sq_le _ (modq_lt' _)
  have hb2 : n2.toNat ≤ 512 * (2047 * 2047) := by
    rw [hn2v]; have := sumsq_le arr.toList (decodeS2_range _ _ _ hdec)
    simpa [harrs] using this
  have hsum : n1.toNat + n2.toNat ≤ 34034726 := by
    have := of_decide_eq_true hnb
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  -- 9. the spec
  obtain ⟨L, hL⟩ : ∃ L, sigLen.toNat = L + 1 := ⟨sigLen.toNat - 1, by omega⟩
  have hpkb : bytesAt s pk 897 = s.mem pk :: body := by
    rw [← hbody, show (897 : Nat) = 896 + 1 from rfl, bytesAt_cons]
  have hsigb : bytesAt s sig sigLen.toNat = s.mem sig :: bytesAt s (sig + 1) L := by
    rw [hL, bytesAt_cons]
  rw [hpkb, hsigb]
  have hrl : (bytesAt s (sig + 1) L).length = L := bytesAt_length _ _ _
  apply verify_of _ _ body _ _ arr carr
  · have := beq_iff_eq.mp hpk9
    rw [hpkh] at this
    rw [← this, c1 _ (by simp; omega)]; simp
  · exact hbl
  · exact hall
  · have := beq_iff_eq.mp hsg39
    rw [hsgh] at this
    rw [← this, c4 _ (by simp; omega)]; simp
  · omega
  · rw [hrl, bytesAt_drop _ _ _ _ (by omega)]
    have e1 : sig + 1 + UInt64.ofNat 40 = sig + 41 := by rw [UInt64.add_assoc]; rfl
    have e2 : L - 40 = sigLen.toNat - 41 := by omega
    have e3 : (L + 1 == 666) = (sigLen == 666) := by
      rw [← hL]; cases hh : sigLen == 666
      · simp at hh ⊢; intro h'; exact hh (UInt64.toNat_inj.mp (by rw [h']; rfl))
      · simp at hh ⊢; rw [hh]; rfl
    rw [e1, e2, e3, hsb]; exact hdec
  · rw [bytesAt_take _ _ _ _ (by omega)]; exact h1024
  · have hcong : ((List.range 512).map fun i => Falcon512.center (Falcon512.modq (((carr[i]! : Nat) : Int) -
        (((Falcon512.mulNtt (arr.map Falcon512.modq) (Falcon512.pkFields body).toArray)[i]! : Nat) : Int))))
        = ((List.range 512).map fun i => Falcon512.center (Falcon512.modq ((A s8 scr C_OFF i : Int) -
        ((Falcon512.mulNtt (arr.map Falcon512.modq) (Falcon512.pkFields body).toArray)[i]! : Int)))) := by
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi; rw [hC i hi]
    rw [hcong, ← hn1v, sqNorm_sumsq arr.toList, ← hn2v]
    exact hsum


/-- The account and instruction-layout checks at the head of `entrypoint`. -/
def checks (input : Ptr) : SolanaM (UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := do
  let (pkAcc, scrAcc, ix, progId) ← Input.parse2 input
  let pkLen ← AccountView.dataLen pkAcc
  SolanaM.require (pkLen ≥ 897) E_ACCOUNTS
  let writable ← AccountView.isWritable scrAcc
  SolanaM.require writable E_ACCOUNTS
  let owned ← pubkeyEq (AccountView.ownerPtr scrAcc) progId
  SolanaM.require owned E_ACCOUNTS
  let scrLen ← AccountView.dataLen scrAcc
  SolanaM.require (scrLen ≥ SCRATCH_LEN) E_ACCOUNTS
  let scr := AccountView.dataPtr scrAcc
  let pk := AccountView.dataPtr pkAcc
  SolanaM.require (ix.len ≥ 2) E_IX
  let sigLen16 ← loadU16 ix.ptr 0
  let sigLen := sigLen16.toUInt64
  SolanaM.require (sigLen ≥ 41 && sigLen + 2 ≤ ix.len) E_IX
  let sig := ix.ptr + 2
  let msgLen := ix.len - 2 - sigLen
  SolanaM.require (msgLen + 40 ≤ BUF_CAP) E_MSG
  return (scr, pk, sig, sigLen, msgLen)

/-- `entrypoint` is `checks` followed by `verifyCore`. -/
theorem entrypoint_split (input : Ptr) :
    entrypoint input = (checks input >>= fun (scr, pk, sig, sigLen, msgLen) =>
      verifyCore scr pk sig sigLen msgLen) := by
  unfold entrypoint checks verifyCore Examples.Falcon512SigRefine.sigPhase hashPhase absorbPhase arithPhase
  simp only [bind_assoc, pure_bind]

/-- A computation that, when it succeeds, leaves the state unchanged. -/
def RO {α : Type} (m : SolanaM α) : Prop := ∀ s a s', m s = .ok a s' → s' = s

theorem RO_bind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (hm : RO m) (hf : ∀ a, RO (f a)) :
    RO (m >>= f) := by
  intro s b s' h
  obtain ⟨a, s1, e1, e2⟩ := bind_inv m f s s' b h
  exact (hf a s1 b s' e2).trans (hm s a s1 e1)

theorem RO_pure {α : Type} (a : α) : RO (pure a : SolanaM α) := by
  intro s b s' h; exact ((SvmStep.ok.inj h).2).symm

theorem RO_load8 (p : Ptr) : RO (rawLoadU8 p) := by
  intro s b s' h; exact ((SvmStep.ok.inj h).2).symm
theorem RO_load16 (p : Ptr) : RO (rawLoadU16 p) := by
  intro s b s' h; exact ((SvmStep.ok.inj h).2).symm
theorem RO_load64 (p : Ptr) : RO (rawLoadU64 p) := by
  intro s b s' h; exact ((SvmStep.ok.inj h).2).symm

theorem RO_require (c : Bool) (e : UInt64) : RO (SolanaM.require c e) := by
  intro s b s' h; exact (require_inv c e s s' b h).2

macro "ro_tac" : tactic => `(tactic| repeat (any_goals first
  | exact RO_pure _ | exact RO_load8 _ | exact RO_load16 _ | exact RO_load64 _
  | exact RO_require _ _ | refine RO_bind _ _ ?_ (fun _ => ?_) | (dsimp only) | split))

theorem RO_nextCursor (acc : AccountView) : RO (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor; ro_tac

theorem RO_skip : ∀ (k : Nat) (cursor n : UInt64), n.toNat < k → RO (Input.skipAccounts cursor n) := by
  intro k; induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro cursor n hk
    rw [Input.skipAccounts]
    split
    · exact RO_pure _
    · rename_i hn
      apply RO_bind _ _ (RO_nextCursor _)
      intro a
      have hn' : n.toNat ≠ 0 := fun hz => hn (UInt64.toNat_inj.mp (by rw [hz]; rfl))
      apply ih
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; show 1 ≤ _; omega)]
      show _ - 1 < _; omega

theorem RO_pubkeyEq (p1 p2 : Ptr) : RO (pubkeyEq p1 p2) := by
  unfold pubkeyEq; ro_tac

/-- The checks only read memory. -/
theorem RO_checks (input : Ptr) : RO (checks input) := by
  unfold checks
  refine RO_bind _ _ ?_ (fun x => ?_)
  · unfold Input.parse2; ro_tac
    all_goals first | exact RO_nextCursor _ | exact RO_skip _ _ _ (Nat.lt_succ_self _)
  · obtain ⟨a, b, c, d⟩ := x
    dsimp only
    ro_tac
    all_goals first | exact RO_pubkeyEq _ _ | (unfold AccountView.isWritable; ro_tac)

/-- What the checks guarantee about the instruction layout. -/
theorem checks_bounds (input : Ptr) (s s0 : SvmState) (scr pk sig sigLen msgLen : UInt64)
    (h : checks input s = .ok (scr, pk, sig, sigLen, msgLen) s0) :
    41 ≤ sigLen.toNat ∧ sigLen.toNat < 65536 ∧ msgLen + 40 ≤ 2048 := by
  unfold checks at h
  obtain ⟨⟨a, b, c, d⟩, s1, _, k1⟩ := bind_inv _ _ _ _ _ h
  dsimp only at k1
  obtain ⟨_, _, _, k2⟩ := bind_inv _ _ _ _ _ k1
  obtain ⟨_, _, _, k3⟩ := bind_inv _ _ _ _ _ k2
  obtain ⟨_, _, _, k4⟩ := bind_inv _ _ _ _ _ k3
  obtain ⟨_, _, _, k5⟩ := bind_inv _ _ _ _ _ k4
  obtain ⟨_, _, _, k6⟩ := bind_inv _ _ _ _ _ k5
  obtain ⟨_, _, _, k7⟩ := bind_inv _ _ _ _ _ k6
  obtain ⟨_, _, _, k8⟩ := bind_inv _ _ _ _ _ k7
  obtain ⟨_, _, _, k9⟩ := bind_inv _ _ _ _ _ k8
  obtain ⟨_, _, _, k10⟩ := bind_inv _ _ _ _ _ k9
  obtain ⟨sl16, _, _, k11⟩ := bind_inv _ _ _ _ _ k10
  obtain ⟨_, _, e12, k12⟩ := bind_inv _ _ _ _ _ k11
  obtain ⟨hb1, _⟩ := require_inv _ _ _ _ _ e12
  obtain ⟨_, _, e13, k13⟩ := bind_inv _ _ _ _ _ k12
  obtain ⟨hb2, _⟩ := require_inv _ _ _ _ _ e13
  have hr := (SvmStep.ok.inj k13).1
  simp only [Prod.mk.injEq] at hr
  obtain ⟨_, _, _, hsl, hml⟩ := hr
  rw [← hsl]; rw [← hsl, ← hml] at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb1 hb2
  refine ⟨?_, ?_, hb2⟩
  · have := hb1.1; exact UInt64.le_iff_toNat_le.mp this
  · have := sl16.toNat_lt; simp [UInt16.toNat_toUInt64]; omega

/-- **End-to-end soundness of the on-chain Falcon-512 verifier.** If `entrypoint` succeeds, the
    pure spec `Falcon512.verify` accepts the public-key bytes, message bytes and signature bytes
    at the addresses the checks parsed, read from the starting state. The remaining hypotheses
    are about the loader's memory layout: the scratch account, the public key and the instruction
    data do not wrap the address space and do not overlap the scratch block. -/
theorem entrypoint_sound (input : Ptr) (s s' : SvmState) (h : entrypoint input s = .ok () s') :
    ∃ scr pk sig sigLen msgLen, checks input s = .ok (scr, pk, sig, sigLen, msgLen) s ∧
      (scr.toNat + 27904 ≤ 2 ^ 64 → pk.toNat + 897 < 2 ^ 64 →
        (pk.toNat + 897 ≤ scr.toNat ∨ scr.toNat + 27904 ≤ pk.toNat) →
        sig.toNat + sigLen.toNat + msgLen.toNat < 2 ^ 64 →
        (sig.toNat + sigLen.toNat + msgLen.toNat ≤ scr.toNat ∨ scr.toNat + 27904 ≤ sig.toNat) →
        Falcon512.verify (bytesAt s pk 897) (bytesAt s (sig + sigLen) msgLen.toNat)
          (bytesAt s sig sigLen.toNat) = true) := by
  rw [entrypoint_split] at h
  obtain ⟨⟨scr, pk, sig, sigLen, msgLen⟩, s0, e, k⟩ := bind_inv _ _ _ _ _ h
  have hs0 : s0 = s := RO_checks input s _ s0 e
  rw [hs0] at e k
  obtain ⟨hsl, hsl2, hml⟩ := checks_bounds input s s scr pk sig sigLen msgLen e
  refine ⟨scr, pk, sig, sigLen, msgLen, e, fun hm hpk hpkd hsig hsd => ?_⟩
  have hml' : msgLen.toNat + 40 ≤ 2048 := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, Nat.mod_eq_of_lt (by show msgLen.toNat + 40 < _; omega)] at hml
    exact hml
  exact verifyCore_sound scr pk sig sigLen msgLen s s' hm hpk hpkd hsl hsl2 hml' hsig hsd k


end Examples.Falcon512EndToEnd

open Lean Elab Command in
#eval show CommandElabM Unit from
  liftTermElabM (LeanSVM.Verify.Hygiene.auditNamespace "Examples.Falcon512EndToEnd.")
