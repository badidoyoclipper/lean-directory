import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases hs : p.shares = 0
  · have hr : p.r0 = 0 ∧ p.r1 = 0 := hempty hs
    unfold addLiq removeLiq
    simp [hs, hr.1, hr.2]
    constructor <;> apply Nat.div_le_of_le_mul <;> omega
  · unfold addLiq removeLiq
    simp only [hs, ↓reduceIte]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hmin : min m (p.shares + m) = m := Nat.min_eq_left (Nat.le_add_left m p.shares)
    simp only [hmin]
    have hk0 : m * p.r0 ≤ a0 * p.shares := by
      have h1 : m ≤ a0 * p.shares / p.r0 := hm ▸ Nat.min_le_left _ _
      calc m * p.r0 ≤ (a0 * p.shares / p.r0) * p.r0 := Nat.mul_le_mul_right p.r0 h1
        _ ≤ a0 * p.shares := Nat.div_mul_le_self _ _
    have hk1 : m * p.r1 ≤ a1 * p.shares := by
      have h1 : m ≤ a1 * p.shares / p.r1 := hm ▸ Nat.min_le_right _ _
      calc m * p.r1 ≤ (a1 * p.shares / p.r1) * p.r1 := Nat.mul_le_mul_right p.r1 h1
        _ ≤ a1 * p.shares := Nat.div_mul_le_self _ _
    constructor
    · apply Nat.div_le_of_le_mul
      have hle : m * (p.r0 + a0) ≤ a0 * (p.shares + m) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm m a0]; omega
      rw [Nat.mul_comm (p.shares + m) a0]; exact hle
    · apply Nat.div_le_of_le_mul
      have hle : m * (p.r1 + a1) ≤ a1 * (p.shares + m) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm m a1]; omega
      rw [Nat.mul_comm (p.shares + m) a1]; exact hle
