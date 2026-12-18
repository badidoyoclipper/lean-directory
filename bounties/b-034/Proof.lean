import LeanGuard

open LeanGuard

private theorem takeN_spec {w : Nat} {bs k r : Bytes}
    (h : takeN w bs = some (k, r)) : bs = k ++ r ∧ k.length = w := by
  unfold takeN at h
  by_cases hw : w ≤ bs.length
  · simp [hw] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · exact (List.take_append_drop w bs).symm
    · simp [List.length_take, hw]
  · simp [hw] at h

private theorem readLE1_spec {bs r : Bytes} {v : Nat}
    (h : readLE 1 bs = some (v, r)) : bs = encLE 1 v ++ r := by
  unfold readLE at h
  cases ht : takeN 1 bs with
  | none => simp [ht] at h
  | some kr =>
    obtain ⟨k, r'⟩ := kr
    simp [ht] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hbs, hklen⟩ := takeN_spec ht
    cases k with
    | nil => simp at hklen
    | cons x xs =>
      cases xs with
      | nil =>
        simp [decLE, encLE] at hbs ⊢
        rw [hbs]
      | cons y ys => simp at hklen

private theorem decCompact_spec {bs r : Bytes} {n : Nat}
    (h : decCompact bs = some (n, r)) : bs = encCompact n ++ r := by
  cases bs with
  | nil => simp [decCompact] at h
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · have hb0 : b0.toNat < 128 := h0
      simp [decCompact, h0] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [encCompact, hb0]
    · have hb0 : 128 ≤ b0.toNat := by
        have : ¬ b0.toNat < 128 := h0
        omega
      have hb0' : b0.toNat < 256 := b0.toNat_lt
      cases r0 with
      | nil => simp [decCompact, h0] at h
      | cons b1 r1 =>
        by_cases h1 : b1 < 0x80
        · have hb1 : b1.toNat < 128 := h1
          by_cases hb1z : b1 = 0
          · simp [decCompact, h0, h1, hb1z] at h
          · have hb1pos : 0 < b1.toNat := by
              cases h' : b1.toNat with
              | zero =>
                exfalso
                apply hb1z
                apply UInt8.toNat.inj
                simp [h']
              | succ k => omega
            simp [decCompact, h0, h1, hb1z] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 : (b0.toNat - 0x80 + 128 * b1.toNat) % 128 + 128 = b0.toNat := by
              omega
            have e2 : (b0.toNat - 0x80 + 128 * b1.toNat) / 128 = b1.toNat := by
              omega
            have hge : ¬ (b0.toNat - 0x80 + 128 * b1.toNat < 0x80) := by omega
            have hlt : b0.toNat - 0x80 + 128 * b1.toNat < 0x4000 := by omega
            unfold encCompact
            rw [if_neg hge, if_pos hlt, e1, e2]
            simp
        · have hb1 : 128 ≤ b1.toNat := by
            have : ¬ b1.toNat < 128 := h1
            omega
          have hb1' : b1.toNat < 256 := b1.toNat_lt
          cases r1 with
          | nil => simp [decCompact, h0, h1] at h
          | cons b2 r2 =>
            by_cases h2 : b2 = 0 ∨ b2 > 3
            · simp [decCompact, h0, h1, h2] at h
            · have hb2z : ¬ b2 = 0 := fun hh => h2 (Or.inl hh)
              have hb2le : ¬ b2 > 3 := fun hh => h2 (Or.inr hh)
              have hb2pos : 0 < b2.toNat := by
                cases h' : b2.toNat with
                | zero =>
                  exfalso
                  apply hb2z
                  apply UInt8.toNat.inj
                  simp [h']
                | succ k => omega
              have hb2 : b2.toNat ≤ 3 := by
                have : ¬ b2.toNat > 3 := hb2le
                omega
              simp [decCompact, h0, h1, hb2z, hb2le] at h
              obtain ⟨rfl, rfl⟩ := h
              have e1 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) % 128 + 128
                  = b0.toNat := by omega
              have e2 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 128 % 128 + 128
                  = b1.toNat := by omega
              have e3 : (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat) / 16384
                  = b2.toNat := by omega
              have hge : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x80) := by
                omega
              have hge2 : ¬ (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat < 0x4000) := by
                omega
              unfold encCompact
              rw [if_neg hge, if_neg hge2, e1, e2, e3]
              simp

private def encKeysB : List Pubkey → Bytes
  | [] => []
  | k :: ks => k ++ encKeysB ks

private theorem readKeys_spec : ∀ (n : Nat) (bs : Bytes) (ks : List Pubkey) (r : Bytes),
    readKeys n bs = some (ks, r) → bs = encKeysB ks ++ r ∧ ks.length = n
  | 0, bs, ks, r, h => by
      simp [readKeys] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [encKeysB]
  | n + 1, bs, ks, r, h => by
      unfold readKeys at h
      cases ht : takeN 32 bs with
      | none => simp [ht] at h
      | some kr =>
        obtain ⟨k, r1⟩ := kr
        cases hk : readKeys n r1 with
        | none => simp [ht, hk] at h
        | some ksr =>
          obtain ⟨ks', r'⟩ := ksr
          simp [ht, hk] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hbs, -⟩ := takeN_spec ht
          obtain ⟨hr1, hlen⟩ := readKeys_spec n r1 ks' r' hk
          constructor
          · rw [hbs, hr1]
            simp [encKeysB, List.append_assoc]
          · simp [hlen]

private def encIxB (ix : CIx) : Bytes :=
  encLE 1 ix.progIdx ++ encCompact ix.accts.length ++ ix.accts.map UInt8.ofNat ++
    encCompact ix.data.length ++ ix.data

private theorem map_ofNat_toNat (bs : Bytes) :
    (bs.map UInt8.toNat).map UInt8.ofNat = bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih => simp [ih]

private theorem map_comp_ofNat_toNat (bs : Bytes) :
    bs.map (UInt8.ofNat ∘ UInt8.toNat) = bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih => simp [ih]

private theorem readIx_spec {bs r : Bytes} {ix : CIx}
    (h : readIx bs = some (ix, r)) : bs = encIxB ix ++ r := by
  unfold readIx at h
  cases h1 : readLE 1 bs with
  | none => simp [h1] at h
  | some pr =>
    obtain ⟨p, r1⟩ := pr
    cases h2 : decCompact r1 with
    | none => simp [h1, h2] at h
    | some nar =>
      obtain ⟨na, r2⟩ := nar
      cases h3 : takeN na r2 with
      | none => simp [h1, h2, h3] at h
      | some asr =>
        obtain ⟨as, r3⟩ := asr
        cases h4 : decCompact r3 with
        | none => simp [h1, h2, h3, h4] at h
        | some ndr =>
          obtain ⟨nd, r4⟩ := ndr
          cases h5 : takeN nd r4 with
          | none => simp [h1, h2, h3, h4, h5] at h
          | some dr =>
            obtain ⟨d, r5⟩ := dr
            simp [h1, h2, h3, h4, h5] at h
            obtain ⟨rfl, rfl⟩ := h
            have e1 := readLE1_spec h1
            have e2 := decCompact_spec h2
            obtain ⟨e3, haslen⟩ := takeN_spec h3
            have e4 := decCompact_spec h4
            obtain ⟨e5, hdlen⟩ := takeN_spec h5
            rw [e1, e2, e3, e4, e5]
            simp [encIxB, List.append_assoc, ← haslen, ← hdlen,
              List.length_map]
            exact (map_comp_ofNat_toNat as).symm

private def encIxsB : List CIx → Bytes
  | [] => []
  | ix :: ixs => encIxB ix ++ encIxsB ixs

private theorem readIxs_spec : ∀ (n : Nat) (bs : Bytes) (ixs : List CIx) (r : Bytes),
    readIxs n bs = some (ixs, r) → bs = encIxsB ixs ++ r ∧ ixs.length = n
  | 0, bs, ixs, r, h => by
      simp [readIxs] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [encIxsB]
  | n + 1, bs, ixs, r, h => by
      unfold readIxs at h
      cases h1 : readIx bs with
      | none => simp [h1] at h
      | some ixr =>
        obtain ⟨ix, r1⟩ := ixr
        cases h2 : readIxs n r1 with
        | none => simp [h1, h2] at h
        | some ixsr =>
          obtain ⟨ixs', r'⟩ := ixsr
          simp [h1, h2] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 := readIx_spec h1
          obtain ⟨e2, hlen⟩ := readIxs_spec n r1 ixs' r' h2
          constructor
          · rw [e1, e2]
            simp [encIxsB, List.append_assoc]
          · simp [hlen]

private def encBodyB (header : Header) (keys : List Pubkey) (bh : Bytes)
    (ixs : List CIx) : Bytes :=
  encLE 1 header.numSig ++ encLE 1 header.numROSigned ++
    encLE 1 header.numROUnsigned ++ encCompact keys.length ++ encKeysB keys ++
    bh ++ encCompact ixs.length ++ encIxsB ixs

private theorem decodeBody_spec {bs r : Bytes} {header : Header}
    {keys : List Pubkey} {bh : Bytes} {ixs : List CIx}
    (h : decodeBody bs = some (header, keys, bh, ixs, r)) :
    bs = encBodyB header keys bh ixs ++ r := by
  unfold decodeBody at h
  cases h1 : readLE 1 bs with
  | none => simp [h1] at h
  | some sr =>
    obtain ⟨s, r1⟩ := sr
    cases h2 : readLE 1 r1 with
    | none => simp [h1, h2] at h
    | some rosr =>
      obtain ⟨ros, r2⟩ := rosr
      cases h3 : readLE 1 r2 with
      | none => simp [h1, h2, h3] at h
      | some rour =>
        obtain ⟨rou, r3⟩ := rour
        cases h4 : decCompact r3 with
        | none => simp [h1, h2, h3, h4] at h
        | some nkr =>
          obtain ⟨nk, r4⟩ := nkr
          cases h5 : readKeys nk r4 with
          | none => simp [h1, h2, h3, h4, h5] at h
          | some ksr =>
            obtain ⟨keys', r5⟩ := ksr
            cases h6 : takeN 32 r5 with
            | none => simp [h1, h2, h3, h4, h5, h6] at h
            | some bhr =>
              obtain ⟨bh', r6⟩ := bhr
              cases h7 : decCompact r6 with
              | none => simp [h1, h2, h3, h4, h5, h6, h7] at h
              | some nir =>
                obtain ⟨ni, r7⟩ := nir
                cases h8 : readIxs ni r7 with
                | none => simp [h1, h2, h3, h4, h5, h6, h7, h8] at h
                | some ixsr =>
                  obtain ⟨ixs', r8⟩ := ixsr
                  simp [h1, h2, h3, h4, h5, h6, h7, h8] at h
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                  have e1 := readLE1_spec h1
                  have e2 := readLE1_spec h2
                  have e3 := readLE1_spec h3
                  have e4 := decCompact_spec h4
                  obtain ⟨e5, hklen⟩ := readKeys_spec nk r4 keys' r5 h5
                  obtain ⟨e6, -⟩ := takeN_spec h6
                  have e7 := decCompact_spec h7
                  obtain ⟨e8, hilen⟩ := readIxs_spec ni r7 ixs' r8 h8
                  rw [e1, e2, e3, e4, e5, e6, e7, e8]
                  simp [encBodyB, List.append_assoc, ← hklen, ← hilen]

private def encMsgB (m : Msg) : Bytes :=
  (if m.versioned then [0x80] else []) ++
    encBodyB m.header m.keys m.blockhash m.ixs ++
    (if m.versioned then [0] else [])

private theorem need_spec {α : Type} {o : Option α} {a : α} {r : Reason}
    (h : need o r = .ok a) : o = some a := by
  cases o with
  | none => simp [need] at h
  | some x =>
    simp [need] at h
    rw [h]

private theorem lookupsTail_spec {r : Bytes}
    (h : lookupsTail r = .ok ()) : r = [0] := by
  unfold lookupsTail at h
  cases hd : decCompact r with
  | none => simp [hd] at h
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    cases n with
    | zero =>
      cases rest with
      | nil =>
        have e := decCompact_spec hd
        simp [encCompact] at e
        exact e
      | cons x xs => simp [hd] at h
    | succ k => simp [hd] at h

private theorem decodeMessage_spec {bs : Bytes} {m : Msg}
    (h : decodeMessage bs = .ok m) : bs = encMsgB m := by
  unfold decodeMessage at h
  cases bs with
  | nil => simp [bind, Except.bind, pure, Except.pure] at h
  | cons b0 r0 =>
    by_cases h0 : b0 < 0x80
    · cases hbody : decodeBody (b0 :: r0) with
      | none =>
        simp [h0, bind, Except.bind, pure, Except.pure, need, hbody] at h
      | some tup =>
        obtain ⟨header, keys, bh, ixs, rest⟩ := tup
        by_cases hrest : rest = []
        · simp [h0, bind, Except.bind, pure, Except.pure, need, hbody, hrest] at h
          obtain rfl := h
          have e := decodeBody_spec hbody
          rw [hrest] at e
          simp [encMsgB, e]
        · simp [h0, bind, Except.bind, pure, Except.pure, need, hbody, hrest] at h
    · by_cases h80 : b0 = 0x80
      · cases hbody : decodeBody r0 with
        | none =>
          simp [h0, h80, bind, Except.bind, pure, Except.pure, need, hbody] at h
        | some tup =>
          obtain ⟨header, keys, bh, ixs, rest⟩ := tup
          cases htail : lookupsTail rest with
          | error e =>
            simp [h0, h80, bind, Except.bind, pure, Except.pure, need, hbody,
              htail, Functor.map, Except.map] at h
          | ok u =>
            simp [h0, h80, bind, Except.bind, pure, Except.pure, need, hbody,
              htail, Functor.map, Except.map] at h
            obtain rfl := h
            have hrest : rest = [0] := lookupsTail_spec htail
            have e := decodeBody_spec hbody
            rw [hrest] at e
            rw [h80]
            simp [encMsgB, e, List.append_assoc]
      · simp [h0, h80, bind, Except.bind, pure, Except.pure] at h

private theorem decodeTx_spec {bs : Bytes} {m : Msg}
    (h : decodeTx bs = .ok m) :
    ∃ sigs : Bytes, sigs.length = 64 * m.header.numSig ∧
      bs = encCompact m.header.numSig ++ sigs ++ encMsgB m := by
  unfold decodeTx at h
  cases h1 : decCompact bs with
  | none => simp [bind, Except.bind, pure, Except.pure, need, h1] at h
  | some nsr =>
    obtain ⟨ns, r1⟩ := nsr
    cases h2 : takeN (64 * ns) r1 with
    | none =>
      simp [bind, Except.bind, pure, Except.pure, need, h1, h2] at h
    | some sigr =>
      obtain ⟨sigs, r2⟩ := sigr
      cases h3 : decodeMessage r2 with
      | error e =>
        simp [bind, Except.bind, pure, Except.pure, need, h1, h2, h3] at h
      | ok m' =>
        by_cases hns : ns = m'.header.numSig
        · simp [bind, Except.bind, pure, Except.pure, need, h1, h2, h3,
            Functor.map, Except.map] at h
          simp [hns] at h
          obtain rfl := h
          refine ⟨sigs, ?_, ?_⟩
          · obtain ⟨-, hlen⟩ := takeN_spec h2
            rw [hlen, hns]
          · have e1 := decCompact_spec h1
            obtain ⟨e2, -⟩ := takeN_spec h2
            have e3 := decodeMessage_spec h3
            rw [e1, e2, e3, hns]
            simp [List.append_assoc]
        · simp [bind, Except.bind, pure, Except.pure, need, h1, h2, h3,
            Functor.map, Except.map] at h
          simp [hns] at h

open LeanGuard in
theorem LeanGuard.decodeTx_same_message (b b' : Bytes) (m : Msg)
    (h : decodeTx b = .ok m) (h' : decodeTx b' = .ok m) :
    ∃ sigs sigs' body : Bytes,
      sigs.length = 64 * m.header.numSig ∧ sigs'.length = 64 * m.header.numSig ∧
      b = encCompact m.header.numSig ++ sigs ++ body ∧
      b' = encCompact m.header.numSig ++ sigs' ++ body := by
  obtain ⟨sigs, hlen, hb⟩ := decodeTx_spec h
  obtain ⟨sigs', hlen', hb'⟩ := decodeTx_spec h'
  exact ⟨sigs, sigs', encMsgB m, hlen, hlen', hb, hb'⟩
