import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

/-- Invariant carried through a run of approve and reject votes: the
approval and rejection lists have no duplicates and are disjoint, every
approver holds the vote permission, and an approved status implies at
least `threshold` approvals. -/
private def VoteInv (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

/-- A successful approve step preserves the invariant. -/
private theorem voteInv_approve (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : VoteInv ms q)
    (h : proposalApprove ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvot, -⟩ := hinv
  have h0 := h
  have hvote : ms.memberHasPermission member .vote = true :=
    (proposalApprove_requires_vote ms q q' member now h).2
  have happ_eq : q'.approved = insertKeySorted member q.approved := by
    unfold proposalApprove at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        cases h
        rfl
    | _ =>
        rw [hst] at h
        cases h
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalApprove_preserves_disjoint_and_nodup ms q q' member now
      hndA hndR hdisj h0
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    rw [happ_eq, mem_insertKeySorted] at hk
    rcases hk with rfl | hk
    · exact hvote
    · exact hvot k hk
  · intro ts happ
    exact proposalApprove_approved_implies_threshold ms q q' member now ts h0 happ

/-- A successful reject step preserves the invariant. Reject only runs on
an active proposal and never sets the approved status, so the threshold
clause holds vacuously after the step. -/
private theorem voteInv_reject (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : VoteInv ms q)
    (h : proposalReject ms q member now = .ok q') : VoteInv ms q' := by
  obtain ⟨hndA, hndR, hdisj, hvot, -⟩ := hinv
  have h0 := h
  have h1 := h
  have happ_eq : q'.approved = removeKey member q.approved := by
    unfold proposalReject at h
    split at h
    · cases h
    split at h
    · cases h
    cases hst : q.status with
    | active _ =>
        rw [hst] at h
        dsimp only at h
        split at h
        · cases h
        split at h
        · cases h
        cases h
        rfl
    | _ =>
        rw [hst] at h
        cases h
  have hnotapp : ∀ ts, q'.status ≠ .approved ts := by
    intro ts happ
    unfold proposalReject at h0
    split at h0
    · cases h0
    split at h0
    · cases h0
    cases hst : q.status with
    | active _ =>
        rw [hst] at h0
        dsimp only at h0
        split at h0
        · cases h0
        split at h0
        · cases h0
        cases h0
        dsimp only at happ
        split at happ
        · cases happ
        · cases happ
    | _ =>
        rw [hst] at h0
        cases h0
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalReject_preserves_disjoint_and_nodup ms q q' member now
      hndA hndR hdisj h1
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    rw [happ_eq] at hk
    exact hvot k (mem_removeKey_imp member k q.approved hk)
  · intro ts happ
    exact absurd happ (hnotapp ts)

/-- The invariant is preserved by any run of approve and reject votes. -/
private theorem voteInv_foldlM (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q0 q : Proposal),
      VoteInv ms q0 →
      votes.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
          if v.1 then proposalApprove ms r v.2.1 v.2.2
          else proposalReject ms r v.2.1 v.2.2) q0 = .ok q →
      VoteInv ms q := by
  intro votes
  induction votes with
  | nil =>
      intro q0 q hinv h
      simp only [List.foldlM_nil] at h
      injection h with h'
      subst h'
      exact hinv
  | cons v vs ih =>
      intro q0 q hinv h
      rw [List.foldlM_cons] at h
      cases hv : v.1 with
      | true =>
          simp only [hv, ite_true] at h
          cases hstep : proposalApprove ms q0 v.2.1 v.2.2 with
          | error e =>
              rw [hstep] at h
              cases h
          | ok q1 =>
              rw [hstep] at h
              exact ih q1 q (voteInv_approve ms q0 q1 v.2.1 v.2.2 hinv hstep) h
      | false =>
          simp only [hv] at h
          cases hstep : proposalReject ms q0 v.2.1 v.2.2 with
          | error e =>
              rw [hstep] at h
              cases h
          | ok q1 =>
              rw [hstep] at h
              exact ih q1 q (voteInv_reject ms q0 q1 v.2.1 v.2.2 hinv hstep) h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinv0 : VoteInv ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' happ'
    simp at happ'
  obtain ⟨hnd, -, -, hvot, hthr⟩ := voteInv_foldlM ms votes p0 p hinv0 hrun
  exact ⟨hnd, hvot, hthr ts happ⟩
