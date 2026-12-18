import LeanBunker.Action
import LeanSVM.Verify

open LeanSVM LeanSVM.Verify
open LeanBunker

private theorem takeOpt_ok {p len off size : UInt64}
    {present : Bool} {voff next : UInt64} {s s' : SvmState}
    (h : Action.takeOpt p len off size s = .ok (present, voff, next) s') :
    s' = s ∧ off < len ∧
    ((s.readU8 (p + off) = 0 ∧ present = false ∧ next = off + 1) ∨
     (s.readU8 (p + off) = 1 ∧ present = true ∧ voff = off + 1 ∧
      next = off + 1 + size ∧ off + 1 + size ≤ len)) := by
  unfold Action.takeOpt at h
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff] at h
  obtain ⟨_, _, ⟨hcond, rfl⟩, h⟩ := h
  obtain ⟨flag, _, ⟨hflag, rfl⟩, h⟩ := h
  have hoff : off < len := of_decide_eq_true hcond
  by_cases hf : flag = 0
  · simp [hf] at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨rfl, hoff, Or.inl ⟨by rw [← hflag, hf], rfl, rfl⟩⟩
  · simp only [hf, beq_iff_eq, ↓reduceIte, bind_ok_iff, require_ok_iff] at h
    obtain ⟨_, _, ⟨hcond2, rfl⟩, h⟩ := h
    simp at h
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
    have h2 : (flag == 1 && off + 1 + size <= len) = true := hcond2
    rw [Bool.and_eq_true] at h2
    have hflag1 : flag = 1 := beq_iff_eq.mp h2.1
    have hle : off + 1 + size ≤ len := of_decide_eq_true h2.2
    exact ⟨rfl, hoff, Or.inr ⟨by rw [← hflag, hflag1], rfl, rfl, rfl, hle⟩⟩

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  unfold LeanBunker.Action.decode at h
  simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff] at h
  obtain ⟨_, _, ⟨-, rfl⟩, t, _, ⟨-, rfl⟩, h⟩ := h
  by_cases ht0 : t = 0
  · rw [ite_eq_left (by simp [ht0])] at h
    simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, pure_ok_iff,
      beq_iff_eq] at h
    obtain ⟨_, _, ⟨hlen, rfl⟩, _, _, ⟨-, rfl⟩, rfl, rfl⟩ := h
    exact Or.inl ⟨ht0, hlen⟩
  by_cases ht1 : t = 1
  · rw [ite_eq_right (by simp [ht0]), ite_eq_left (by simp [ht1])] at h
    simp only [bind_ok_iff, require_ok_iff, pure_ok_iff, beq_iff_eq] at h
    obtain ⟨_, _, ⟨hlen, rfl⟩, rfl, rfl⟩ := h
    exact Or.inr (Or.inl ⟨ht1, hlen⟩)
  by_cases ht2 : t = 2
  · rw [ite_eq_right (by simp [ht0]), ite_eq_right (by simp [ht1]),
      ite_eq_left (by simp [ht2])] at h
    simp only [bind_ok_iff, require_ok_iff, beq_iff_eq] at h
    obtain ⟨⟨hu, tu, o1⟩, sx, hx, ⟨he, te, o2⟩, sy, hx1, ⟨hc, cu, o3⟩, sz, hx2,
      _, sw, ⟨ho3len, rfl⟩, h⟩ := h
    obtain ⟨rfl, -, h1⟩ := takeOpt_ok hx
    obtain ⟨rfl, -, h2⟩ := takeOpt_ok hx1
    obtain ⟨rfl, -, h3⟩ := takeOpt_ok hx2
    have hf1 : sw.readU8 (p + 33) = if hu then 1 else 0 := by
      rcases h1 with ⟨h1, rfl, -⟩ | ⟨h1, rfl, -, -, -⟩ <;> simp [h1]
    have ho1 : o1 = 34 + if hu then 8 else 0 := by
      rcases h1 with ⟨-, rfl, h1⟩ | ⟨-, rfl, -, h1, -⟩ <;> simp [h1]
    have hf2 : sw.readU8 (p + o1) = if he then 1 else 0 := by
      rcases h2 with ⟨h2, rfl, -⟩ | ⟨h2, rfl, -, -, -⟩ <;> simp [h2]
    have ho2 : o2 = o1 + 1 + if he then 8 else 0 := by
      rcases h2 with ⟨-, rfl, h2⟩ | ⟨-, rfl, -, h2, -⟩ <;> simp [h2]
    have hf3 : sw.readU8 (p + o2) = if hc then 1 else 0 := by
      rcases h3 with ⟨h3, rfl, -⟩ | ⟨h3, rfl, -, -, -⟩ <;> simp [h3]
    have ho3 : o3 = o2 + 1 + if hc then 32 else 0 := by
      rcases h3 with ⟨-, rfl, h3⟩ | ⟨-, rfl, -, h3, -⟩ <;> simp [h3]
    cases hu <;> cases he <;> cases hc <;> (try dsimp only at h) <;>
      simp only [bind_ok_iff, loadU64_ok_iff, pure_ok_iff, Bool.false_eq_true, ↓reduceIte] at h <;>
      obtain ⟨_, _, ⟨_, rfl⟩, _, _, ⟨_, rfl⟩, rfl, rfl⟩ := h <;>
      exact Or.inr (Or.inr (Or.inl ⟨ht2, hf1,
        by simpa [UInt64.add_assoc, ho1] using hf2,
        by simpa [UInt64.add_assoc, ho1, ho2] using hf3,
        by simp [← ho3len, ho3, ho2, ho1]⟩))
  by_cases ht3 : t = 3
  · rw [ite_eq_right (by simp [ht0]), ite_eq_right (by simp [ht1]),
      ite_eq_right (by simp [ht2]), ite_eq_left (by simp [ht3])] at h
    simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff, pure_ok_iff,
      beq_iff_eq] at h
    obtain ⟨_, _, ⟨hlen, rfl⟩, _, _, ⟨-, rfl⟩, rfl, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht3, hlen⟩)))
  by_cases ht4 : t = 4
  · rw [ite_eq_right (by simp [ht0]), ite_eq_right (by simp [ht1]),
      ite_eq_right (by simp [ht2]), ite_eq_right (by simp [ht3]),
      ite_eq_left (by simp [ht4])] at h
    simp only [bind_ok_iff, require_ok_iff, loadU8_ok_iff, pure_ok_iff,
      beq_iff_eq] at h
    obtain ⟨_, _, ⟨hlen, rfl⟩, _, _, ⟨-, rfl⟩, rfl, rfl⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ht4, hlen⟩)))
  · rw [ite_eq_right (by simp [ht0]), ite_eq_right (by simp [ht1]),
      ite_eq_right (by simp [ht2]), ite_eq_right (by simp [ht3]),
      ite_eq_right (by simp [ht4])] at h
    simp only [fail_ok_iff] at h
