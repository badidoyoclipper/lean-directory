import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  -- The account count check must pass, otherwise the entrypoint fails nonzero.
  have hcount : state.readU64 input = 2 := by
    by_cases h : state.readU64 input = 2
    · exact h
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, SolanaM.require, SolanaM.pure, Pure.pure, SolanaM.fail,
        Err.invalidArgument, h] at accepted
  -- Parse the two accounts. The second one is `authority` by hypothesis, and
  -- parsing only reads, so the state is unchanged.
  obtain ⟨after, hafter⟩ :
      ∃ after, AccountView.nextCursor authority state = .ok after state := by
    rw [AccountView.nextCursor_exact]
    exact ⟨_, rfl⟩
  have hskip : Input.skipAccounts after 0 state = .ok after state := by
    simp [Input.skipAccounts, SolanaM.pure]
  have hparse : Input.parse2 input state =
      .ok ((Input.firstAccount input), authority, ⟨after + 8, state.readU64 after⟩,
        after + 8 + state.readU64 after) state := by
    simp [Input.parse2, Input.numAccounts, rawLoadU64, SolanaM.require, Bind.bind,
      SolanaM.bind, Pure.pure, SolanaM.pure, Pure.pure, hcount, second, hafter, hskip]
  have hixlen : state.readU64 after = 24 := by
    by_cases h : state.readU64 after = 24
    · exact h
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, h,
        Err.invalidInstructionData] at accepted
  rw [hixlen] at hparse
  have hndq : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker := by
    by_cases h : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
    · exact h
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, h,
        Err.invalidAccountData] at accepted
  have hnda : state.readU8 authority = ABI.nonDupMarker := by
    by_cases h : state.readU8 authority = ABI.nonDupMarker
    · exact h
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, hndq, h,
        Err.invalidAccountData] at accepted
  have hwrit : state.readU8 ((Input.firstAccount input) + ABI.accIsWritableOffset) ≠ 0 := by
    by_cases h : state.readU8 ((Input.firstAccount input) + ABI.accIsWritableOffset) = 0
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, hndq, hnda, h,
        Err.invalidAccountData] at accepted
    · exact h
  have hsign : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 := by
    by_cases h : state.readU8 (authority + ABI.accIsSignerOffset) = 0
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, hndq, hnda,
        hwrit, h, Err.missingRequiredSignature] at accepted
    · exact h
  have hownerCheck : pubkeyEq (AccountView.ownerPtr (Input.firstAccount input)) (after + 8 + 24) state =
      .ok (decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
        readPubkey state (after + 8 + 24))) state :=
    (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩
  have howner : readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
      readPubkey state (after + 8 + 24) := by
    by_cases h : readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
        readPubkey state (after + 8 + 24)
    · exact h
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, hndq, hnda,
        hwrit, hsign, hownerCheck, h, Err.illegalOwner] at accepted
  have hsize : state.readU64 ((Input.firstAccount input) + ABI.accDataLenOffset) = 72 := by
    by_cases h : state.readU64 ((Input.firstAccount input) + ABI.accDataLenOffset) = 72
    · exact h
    · exfalso
      simp [Foundra.SpendQuota.entrypoint, SolanaM.runEntry, Bind.bind, SolanaM.bind,
        Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
        SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
        AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
        requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, hndq, hnda,
        hwrit, hsign, hownerCheck, howner, h, Err.invalidAccountData] at accepted
  -- All entrypoint checks pass, so success is success of the dispatch branch.
  have hentry : Foundra.SpendQuota.entrypoint input state =
      (if state.readU64 (after + 8) == 1 then
        Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
          (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
      else if state.readU64 (after + 8) == 2 then
        Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
          (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
      else SolanaM.fail Err.invalidInstructionData) state := by
    simp [Foundra.SpendQuota.entrypoint, Bind.bind, SolanaM.bind,
      Input.numAccounts, rawLoadU64, rawLoadU8, SolanaM.require, SolanaM.pure, Pure.pure,
      SolanaM.fail, AccountView.requireNonDup, AccountView.requireWritable,
      AccountView.requireSigner, AccountView.isWritable, AccountView.isSigner,
      requireKeyEq, AccountView.dataLen, loadU64, hcount, hparse, hndq, hnda,
      hwrit, hsign, hownerCheck, howner, hsize]
  have hdispatch : SolanaM.runEntry
      (if state.readU64 (after + 8) == 1 then
        Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
          (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
      else if state.readU64 (after + 8) == 2 then
        Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
          (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
      else SolanaM.fail Err.invalidInstructionData) state = (0, result) := by
    have hEq : SolanaM.runEntry (Foundra.SpendQuota.entrypoint input) state =
        SolanaM.runEntry
          (if state.readU64 (after + 8) == 1 then
            Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
              (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
          else if state.readU64 (after + 8) == 2 then
            Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
              (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16))
          else SolanaM.fail Err.invalidInstructionData) state := by
      unfold SolanaM.runEntry
      rw [hentry]
    rw [hEq] at accepted
    exact accepted
  have hkey : readPubkey state
        (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
    by_cases hop1 : state.readU64 (after + 8) = 1
    · exfalso
      simp only [hop1, beq_self_eq_true, ↓reduceIte] at hdispatch
      have hversion : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) ≠ 0 := by
        rw [initialized]
        decide
      have hinit := Foundra.SpendQuota.initializeQuotaRejectsInitialized (Input.firstAccount input) authority
        (state.readU64 (after + 8 + 8)) (state.readU64 (after + 8 + 16)) state hversion
      rw [hdispatch] at hinit
      exact hinit.1 rfl
    · by_cases hop2 : state.readU64 (after + 8) = 2
      · simp only [hop1, hop2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          at hdispatch
        by_cases key : readPubkey state
              (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset) =
            readPubkey state (AccountView.keyPtr authority)
        · exact key
        · exfalso
          have hversion : state.readU64 ((Input.firstAccount input) + ABI.accDataOffset) = 1 := initialized
          have keyCheck : pubkeyEq
                (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset)
                (AccountView.keyPtr authority) state =
              .ok (decide (readPubkey state
                  (AccountView.dataPtr (Input.firstAccount input) + Foundra.SpendQuota.authorityOffset) =
                readPubkey state (AccountView.keyPtr authority))) state :=
            (pubkeyEq_ok_iff _ _ _ state state).mpr ⟨rfl, rfl⟩
          simp [Foundra.SpendQuota.reserveQuota, SolanaM.runEntry, Bind.bind,
            SolanaM.bind, AccountView.readDataU64, rawLoadU64, SolanaM.require,
            SolanaM.pure, Pure.pure, SolanaM.fail, requireKeyEq, hversion, keyCheck, key,
            Err.incorrectProgramId] at hdispatch
      · exfalso
        simp [hop1, hop2, SolanaM.runEntry, SolanaM.fail,
          Err.invalidInstructionData] at hdispatch
  exact ⟨hsign, hkey⟩
