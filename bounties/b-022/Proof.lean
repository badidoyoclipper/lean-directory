import Geppetto

open LeanSVM LeanSVM.Verify

private theorem readU64_writeU64_ne {s : SvmState} {a b v : UInt64}
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat)
    (ha : a.toNat + 8 < 2 ^ 64) (hb : b.toNat + 8 < 2 ^ 64) :
    (s.writeU64 a v).readU64 b = s.readU64 b := by
  have h8 : (8 : UInt64).toNat = 8 := rfl
  apply SvmState.readU64_writeU64_disjoint
  · rcases h with h | h
    · left
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
      omega
    · right
      rw [UInt64.le_iff_toNat_le, u64_add_toNat_noWrap (by omega)]
      omega
  · rw [UInt64.le_iff_toNat_le]
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  · rw [UInt64.le_iff_toNat_le]
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega

private theorem mem_writeU64_out {s : SvmState} {a x v : UInt64}
    (ha : a.toNat + 8 < 2 ^ 64)
    (hd : x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) :
    (s.writeU64 a v).mem x = s.mem x :=
  LeanSVM.CPI.mem_writeU64_outside_nat s a x v ha hd

private theorem mem_writeU64_zero_in {s : SvmState} {a x : UInt64}
    (ha : a.toNat + 8 < 2 ^ 64)
    (hx1 : a.toNat ≤ x.toNat) (hx2 : x.toNat < a.toNat + 8) :
    (s.writeU64 a 0).mem x = 0 :=
  LeanSVM.CPI.mem_writeU64_zero_inside s a x ha hx1 hx2

private theorem owner_bytes_of_writes (s0 : SvmState) (target k : UInt64)
    (ht : target.toNat ≤ 2 ^ 64 - 256) (hk : k < 32) :
    ((((s0.writeU64 (target + 40) 0).writeU64 (target + 48) 0).writeU64
      (target + 56) 0).writeU64 (target + 64) 0).mem (target + 40 + k) = 0 := by
  have hkNat : k.toNat < 32 := by
    have hlt := UInt64.lt_iff_toNat_lt.mp hk
    have h32 : (32 : UInt64).toNat = 32 := rfl
    omega
  have ht40 : (target + 40).toNat = target.toNat + 40 := by
    have h1 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht48 : (target + 48).toNat = target.toNat + 48 := by
    have h1 : (48 : UInt64).toNat = 48 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht56 : (target + 56).toNat = target.toNat + 56 := by
    have h1 : (56 : UInt64).toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht64 : (target + 64).toNat = target.toNat + 64 := by
    have h1 : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have hx : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
    rw [u64_add_toNat_noWrap (by omega), ht40]
  by_cases hk8 : k.toNat < 8
  · repeat rw [mem_writeU64_out (by omega) (by omega)]
    exact mem_writeU64_zero_in (by omega) (by omega) (by omega)
  · by_cases hk16 : k.toNat < 16
    · repeat rw [mem_writeU64_out (by omega) (by omega)]
      exact mem_writeU64_zero_in (by omega) (by omega) (by omega)
    · by_cases hk24 : k.toNat < 24
      · repeat rw [mem_writeU64_out (by omega) (by omega)]
        exact mem_writeU64_zero_in (by omega) (by omega) (by omega)
      · repeat rw [mem_writeU64_out (by omega) (by omega)]
        exact mem_writeU64_zero_in (by omega) (by omega) (by omega)

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  have htgtNat : target.toNat ≤ 2 ^ 64 - 256 := by
    have hle := UInt64.le_iff_toNat_le.mp htgt
    have hmax : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 2 ^ 64 - 256 := by decide
    omega
  have hrecNat : (recipient + ABI.accLamportsOffset).toNat ≤ 2 ^ 64 - 9 := by
    have hle := UInt64.le_iff_toNat_le.mp hrec
    have hmax : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := by decide
    omega
  have ht40 : (target + 40).toNat = target.toNat + 40 := by
    have h1 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht48 : (target + 48).toNat = target.toNat + 48 := by
    have h1 : (48 : UInt64).toNat = 48 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht56 : (target + 56).toNat = target.toNat + 56 := by
    have h1 : (56 : UInt64).toNat = 56 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht64 : (target + 64).toNat = target.toNat + 64 := by
    have h1 : (64 : UInt64).toNat = 64 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht72 : (target + ABI.accLamportsOffset).toNat = target.toNat + 72 := by
    have h1 : ABI.accLamportsOffset.toNat = 72 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht80 : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 := by
    have h1 : ABI.accDataLenOffset.toNat = 80 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have ht88 : (target + ABI.accDataOffset).toNat = target.toNat + 88 := by
    have h1 : ABI.accDataOffset.toNat = 88 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have htOwn : (target + ABI.accOwnerOffset).toNat = target.toNat + 40 := by
    have h1 : ABI.accOwnerOffset.toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega), h1]
  have hdisjNat : (recipient + ABI.accLamportsOffset).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + ABI.accLamportsOffset).toNat := by
    rcases hdisj with hd | hd
    · left
      have hle := UInt64.le_iff_toNat_le.mp hd
      have e1 : (recipient + ABI.accLamportsOffset + 8).toNat =
          (recipient + ABI.accLamportsOffset).toNat + 8 := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [u64_add_toNat_noWrap (by omega), h8]
      omega
    · right
      have hle := UInt64.le_iff_toNat_le.mp hd
      have e1 : (target + ABI.accDataOffset + 8).toNat = target.toNat + 96 := by
        have h8 : (8 : UInt64).toNat = 8 := rfl
        rw [u64_add_toNat_noWrap (by omega), ht88, h8]
      omega
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target
      Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1
      with ⟨hsw1, -⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient
        Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2
        with ⟨hsw2, -⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target)
          (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · simp only [Bool.not_false, SolanaM.require, SolanaM.pure, ↓reduceIte] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64
              (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h
            have hspec :=
              (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            rw [hspec.2.2.2] at h
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only at h
            have e48 : target + ABI.accOwnerOffset + 8 = target + 48 :=
              u64_add_assoc target ABI.accOwnerOffset 8
            have e56 : target + ABI.accOwnerOffset + 16 = target + 56 :=
              u64_add_assoc target ABI.accOwnerOffset 16
            have e64 : target + ABI.accOwnerOffset + 24 = target + 64 :=
              u64_add_assoc target ABI.accOwnerOffset 24
            rw [e48, e56, e64] at h
            split at h <;> cases h <;> refine ⟨?_, ?_, ?_, ?_⟩
            all_goals first
              | (repeat rw [readU64_writeU64_ne (by omega) (by omega) (by omega)]
                 rw [SvmState.readU64_writeU64_same]
                 try rw [hspec.2.1])
              | (intro k hk
                 exact owner_bytes_of_writes _ target k htgtNat hk)
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
