import LeanGuard

open LeanGuard

private theorem takeN_spec {w : Nat} {bs a r : Bytes}
    (h : takeN w bs = some (a, r)) : a.length = w ∧ a ++ r = bs := by
  unfold takeN at h
  split at h
  · rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · simp [List.length_take, Nat.min_eq_left hw]
    · exact List.take_append_drop w bs
  · simp at h

private theorem decLE_lt (bs : Bytes) : decLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [decLE]
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    simp only [decLE, List.length_cons, Nat.pow_succ]
    omega

private theorem encLE_decLE (bs : Bytes) : encLE bs.length (decLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hmod : (b.toNat + 256 * decLE bs) % 256 = b.toNat := by omega
    have hdiv : (b.toNat + 256 * decLE bs) / 256 = decLE bs := by omega
    simp only [List.length_cons, decLE, encLE, hmod, hdiv, ih]
    congr 1
    exact UInt8.ofNat_toNat

private theorem readLE_spec {w : Nat} {bs r : Bytes} {n : Nat}
    (h : readLE w bs = some (n, r)) : n < 256 ^ w ∧ encLE w n ++ r = bs := by
  unfold readLE at h
  cases ht : takeN w bs with
  | none => simp [ht] at h
  | some p =>
    obtain ⟨a, r'⟩ := p
    simp only [ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlen, happ⟩ := takeN_spec ht
    constructor
    · have hlt := decLE_lt a
      rwa [hlen] at hlt
    · have henc : encLE w (decLE a) = a := by
        rw [← hlen]; exact encLE_decLE a
      rw [henc]; exact happ

private theorem done_spec {α : Type} {a b : α} {r : Bytes}
    (h : done a r = some b) : r = [] ∧ b = a := by
  unfold done at h
  split at h
  · rename_i hr
    exact ⟨hr, (Option.some.inj h).symm⟩
  · simp at h

private theorem decodeOptKey_spec {bs r : Bytes} {k : Option Pubkey}
    (h : decodeOptKey bs = some (k, r)) :
    (∀ key, k = some key → key.length = 32) ∧
    (match k with | none => [0] | some key => 1 :: key) ++ r = bs := by
  unfold decodeOptKey at h
  split at h
  · rename_i _ r0
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    constructor
    · intro key hk; simp at hk
    · rfl
  · rename_i _ r0
    obtain ⟨⟨key, r1⟩, ht, hkr⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at hkr
    obtain ⟨rfl, rfl⟩ := hkr
    obtain ⟨hlen, happ⟩ := takeN_spec ht
    constructor
    · intro key' hk
      simp only [Option.some.injEq] at hk
      rw [← hk]; exact hlen
    · show (1 :: key) ++ r1 = 1 :: r0
      rw [List.cons_append, happ]
  · simp at h

open LeanGuard in
theorem LeanGuard.decodeOp_canonical (k : Kind) (d : Bytes) (op : Op)
    (h : decodeOp k d = some op) :
    op.kind = k ∧ op.WellFormed ∧ encodeOp op = d := by
  cases k with
  | system =>
    simp only [decodeOp] at h
    unfold decodeSystem at h
    split at h
    · rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨n, r1⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        obtain ⟨hn, henc⟩ := readLE_spec hr
        simp only [List.append_nil] at henc
        refine ⟨rfl, ?_, ?_⟩
        · show n < 2 ^ 64; exact hn
        · show [2, 0, 0, 0] ++ encLE 8 n = 2 :: 0 :: 0 :: 0 :: r0
          rw [henc]; rfl
    · contradiction
  | token =>
    simp only [decodeOp] at h
    unfold decodeToken at h
    split at h
    · -- tokTransfer
      rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        obtain ⟨ha, henc⟩ := readLE_spec hr
        simp only [List.append_nil] at henc
        refine ⟨rfl, ?_, ?_⟩
        · show a < 2 ^ 64; exact ha
        · show 3 :: encLE 8 a = 3 :: r0; rw [henc]
    · -- tokTransferChecked
      rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [hr] at h
        cases hr2 : readLE 1 r1 with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨dc, r2⟩ := p2
          simp [hr2] at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨ha, henc⟩ := readLE_spec hr
          obtain ⟨hd, henc2⟩ := readLE_spec hr2
          simp only [List.append_nil] at henc2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ dc < 2 ^ 8; exact ⟨ha, hd⟩
          · show 12 :: (encLE 8 a ++ encLE 1 dc) = 12 :: r0
            congr 1; rw [henc2]; exact henc
    · -- tokApprove
      rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        obtain ⟨ha, henc⟩ := readLE_spec hr
        simp only [List.append_nil] at henc
        refine ⟨rfl, ?_, ?_⟩
        · show a < 2 ^ 64; exact ha
        · show 4 :: encLE 8 a = 4 :: r0; rw [henc]
    · -- tokApproveChecked
      rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [hr] at h
        cases hr2 : readLE 1 r1 with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨dc, r2⟩ := p2
          simp [hr2] at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨ha, henc⟩ := readLE_spec hr
          obtain ⟨hd, henc2⟩ := readLE_spec hr2
          simp only [List.append_nil] at henc2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ dc < 2 ^ 8; exact ⟨ha, hd⟩
          · show 13 :: (encLE 8 a ++ encLE 1 dc) = 13 :: r0
            congr 1; rw [henc2]; exact henc
    · -- tokSetAuthority
      rename_i _ r0
      cases hr : readLE 1 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨t, r1⟩ := p
        simp [hr] at h
        cases hk : decodeOptKey r1 with
        | none => simp [hk] at h
        | some p2 =>
          obtain ⟨kopt, r2⟩ := p2
          simp [hk] at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨ht, henc⟩ := readLE_spec hr
          obtain ⟨hklen, hkopt⟩ := decodeOptKey_spec hk
          simp only [List.append_nil] at hkopt
          refine ⟨rfl, ?_, ?_⟩
          · show t < 2 ^ 8 ∧ ∀ key, kopt = some key → key.length = 32
            exact ⟨ht, hklen⟩
          · cases kopt with
            | none =>
              show (6 :: encLE 1 t) ++ [0] = 6 :: r0
              rw [show [0] = r1 from hkopt, List.cons_append, henc]
            | some key =>
              show (6 :: encLE 1 t) ++ 1 :: key = 6 :: r0
              rw [show 1 :: key = r1 from hkopt, List.cons_append, henc]
    · -- tokClose
      rename_i _ r0
      obtain ⟨rfl, rfl⟩ := done_spec h
      exact ⟨rfl, trivial, rfl⟩
    · -- tokBurn
      rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        obtain ⟨ha, henc⟩ := readLE_spec hr
        simp only [List.append_nil] at henc
        refine ⟨rfl, ?_, ?_⟩
        · show a < 2 ^ 64; exact ha
        · show 8 :: encLE 8 a = 8 :: r0; rw [henc]
    · -- tokBurnChecked
      rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨a, r1⟩ := p
        simp [hr] at h
        cases hr2 : readLE 1 r1 with
        | none => simp [hr2] at h
        | some p2 =>
          obtain ⟨dc, r2⟩ := p2
          simp [hr2] at h
          obtain ⟨rfl, rfl⟩ := done_spec h
          obtain ⟨ha, henc⟩ := readLE_spec hr
          obtain ⟨hd, henc2⟩ := readLE_spec hr2
          simp only [List.append_nil] at henc2
          refine ⟨rfl, ?_, ?_⟩
          · show a < 2 ^ 64 ∧ dc < 2 ^ 8; exact ⟨ha, hd⟩
          · show 15 :: (encLE 8 a ++ encLE 1 dc) = 15 :: r0
            congr 1; rw [henc2]; exact henc
    · contradiction
  | computeBudget =>
    simp only [decodeOp] at h
    unfold decodeComputeBudget at h
    split at h
    · rename_i _ r0
      cases hr : readLE 4 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨u, r1⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        obtain ⟨hu, henc⟩ := readLE_spec hr
        simp only [List.append_nil] at henc
        refine ⟨rfl, ?_, ?_⟩
        · show u < 2 ^ 32; exact hu
        · show 2 :: encLE 4 u = 2 :: r0; rw [henc]
    · rename_i _ r0
      cases hr : readLE 8 r0 with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨p', r1⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := done_spec h
        obtain ⟨hp, henc⟩ := readLE_spec hr
        simp only [List.append_nil] at henc
        refine ⟨rfl, ?_, ?_⟩
        · show p' < 2 ^ 64; exact hp
        · show 3 :: encLE 8 p' = 3 :: r0; rw [henc]
    · contradiction
  | escrow =>
    simp only [decodeOp] at h
    cases he : decodeEsc d with
    | none => simp [he] at h
    | some e =>
      simp [he] at h
      subst h
      unfold decodeEsc at he
      split at he
      · -- openEscrow
        rename_i _ r0
        cases ht : takeN 284 r0 with
        | none => simp [ht] at he
        | some p =>
          obtain ⟨a, r1⟩ := p
          simp [ht] at he
          obtain ⟨rfl, rfl⟩ := done_spec he
          obtain ⟨hlen, happ⟩ := takeN_spec ht
          simp only [List.append_nil] at happ
          refine ⟨rfl, ?_, ?_⟩
          · show a.length = 284; exact hlen
          · show 0 :: a = 0 :: r0; rw [happ]
      · -- commit
        rename_i _ r0
        cases ht : takeN 32 r0 with
        | none => simp [ht] at he
        | some p =>
          obtain ⟨a, r1⟩ := p
          simp [ht] at he
          obtain ⟨rfl, rfl⟩ := done_spec he
          obtain ⟨hlen, happ⟩ := takeN_spec ht
          simp only [List.append_nil] at happ
          refine ⟨rfl, ?_, ?_⟩
          · show a.length = 32; exact hlen
          · show 1 :: a = 1 :: r0; rw [happ]
      · -- release
        rename_i _ r0
        cases ht1 : takeN 32 r0 with
        | none => simp [ht1] at he
        | some p1 =>
          obtain ⟨ph, r1⟩ := p1
          simp [ht1] at he
          cases ht2 : takeN 32 r1 with
          | none => simp [ht2] at he
          | some p2 =>
            obtain ⟨pay, r2⟩ := p2
            simp [ht2] at he
            cases ht3 : takeN 32 r2 with
            | none => simp [ht3] at he
            | some p3 =>
              obtain ⟨salt, r3⟩ := p3
              simp [ht3] at he
              cases hr : readLE 4 r3 with
              | none => simp [hr] at he
              | some p4 =>
                obtain ⟨n, r4⟩ := p4
                simp [hr] at he
                cases ht5 : takeN n r4 with
                | none => simp [ht5] at he
                | some p5 =>
                  obtain ⟨proof, r5⟩ := p5
                  simp [ht5] at he
                  cases ht6 : takeN 105 r5 with
                  | none => simp [ht6] at he
                  | some p6 =>
                    obtain ⟨pv, r6⟩ := p6
                    simp [ht6] at he
                    obtain ⟨rfl, rfl⟩ := done_spec he
                    obtain ⟨hlen1, happ1⟩ := takeN_spec ht1
                    obtain ⟨hlen2, happ2⟩ := takeN_spec ht2
                    obtain ⟨hlen3, happ3⟩ := takeN_spec ht3
                    obtain ⟨hn, henc⟩ := readLE_spec hr
                    obtain ⟨hlen5, happ5⟩ := takeN_spec ht5
                    obtain ⟨hlen6, happ6⟩ := takeN_spec ht6
                    simp only [List.append_nil] at happ6
                    refine ⟨rfl, ?_, ?_⟩
                    · show ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧
                        proof.length < 2 ^ 32 ∧ pv.length = 105
                      refine ⟨hlen1, hlen2, hlen3, ?_, hlen6⟩
                      rw [hlen5]; exact hn
                    · show 2 :: (ph ++ (pay ++ (salt ++
                          (encLE 4 proof.length ++ (proof ++ pv))))) = 2 :: r0
                      congr 1
                      rw [hlen5, happ6, happ5, henc, happ3, happ2, happ1]
      · -- withdraw
        obtain rfl := Option.some.inj he
        exact ⟨rfl, trivial, rfl⟩
      · -- closeCommitment
        obtain rfl := Option.some.inj he
        exact ⟨rfl, trivial, rfl⟩
      · -- rotateAttestor
        rename_i _ r0
        cases ht : takeN 32 r0 with
        | none => simp [ht] at he
        | some p =>
          obtain ⟨a, r1⟩ := p
          simp [ht] at he
          obtain ⟨rfl, rfl⟩ := done_spec he
          obtain ⟨hlen, happ⟩ := takeN_spec ht
          simp only [List.append_nil] at happ
          refine ⟨rfl, ?_, ?_⟩
          · show a.length = 32; exact hlen
          · show 5 :: a = 5 :: r0; rw [happ]
      · contradiction
  | ata =>
    simp only [decodeOp] at h
    unfold decodeAta at h
    split at h
    · obtain rfl := Option.some.inj h
      exact ⟨rfl, trivial, rfl⟩
    · contradiction
  | memo =>
    simp only [decodeOp] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, trivial, rfl⟩
