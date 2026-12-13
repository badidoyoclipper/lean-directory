import OrcaWhirlpoolMath
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math

theorem lo_u128_spec (a : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 a ⦃ r => r.val = a.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
  simp [math.u256_math.U64_MAX]
  rw [show U64.rMax = 2^64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem hi_u128_spec (a : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 a ⦃ r => r.val = a.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
  have _sp_lo_u128_spec := @lo_u128_spec
  step* <;> try clear _sp_lo_u128_spec
  · unfold math.u256_math.U64_RESOLUTION; decide
  · unfold math.u256_math.U64_RESOLUTION at r_post
    simp_all [Nat.shiftRight_eq_div_pow]

def val256 (w : math.u256_math.U256Muldiv) : Nat :=
  (w.items.val.getD 0 0#u64).val + (w.items.val.getD 1 0#u64).val * 2^64 +
  (w.items.val.getD 2 0#u64).val * 2^128 + (w.items.val.getD 3 0#u64).val * 2^192

theorem u64_max_spec :
    math.u256_math.U64_MAX ⦃ r => r.val = 2^64 - 1 ⦄ := by
  unfold math.u256_math.U64_MAX
  simp
  rfl

theorem lo_spec (a : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo a ⦃ r => r.val = a.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec
  simp_all
  rw [show (18446744073709551615 : Nat) = 2^64 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem hi_spec (a : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi a ⦃ r => r.val = a.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec
  · unfold math.u256_math.U64_RESOLUTION; decide
  · unfold math.u256_math.U64_RESOLUTION at *
    simp_all [Nat.shiftRight_eq_div_pow]
    have ha : a.val < 2^128 := a.hBounds
    omega


theorem or_mul_two_pow (x y : Nat) (hy : y < 2^64) : (x * 2^64) ||| y = x * 2^64 + y := by
  have h1 : ((x * 2^64) ||| y) / 2^64 = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hyf : y.testBit (i + 64) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_div_two_pow (n := 64) _ i, Nat.testBit_or, Nat.testBit_mul_two_pow, hyf]
    simp
  have h2 : ((x * 2^64) ||| y) % 2^64 = y := by
    rw [Nat.or_mod_two_pow, Nat.mul_mod_left, Nat.mod_eq_of_lt hy]
    simp
  have h3 := Nat.div_add_mod ((x * 2^64) ||| y) (2^64)
  rw [h1, h2] at h3
  omega

theorem hi_lo_spec (hi lo : Std.U64) :
    math.u256_math.hi_lo hi lo ⦃ r => r.val = hi.val * 2^64 + lo.val ⦄ := by
  unfold math.u256_math.hi_lo
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec
  · unfold math.u256_math.U64_RESOLUTION; decide
  · unfold math.u256_math.U64_RESOLUTION at *
    simp_all [Nat.shiftLeft_eq]
    have hhi : hi.val < 2^64 := hi.hBounds
    have hlo : lo.val < 2^64 := lo.hBounds
    simp only [U128.size, U128.numBits]
    show hi.val * 2^64 % 2^128 ||| lo.val = hi.val * 2^64 + lo.val
    rw [Nat.mod_eq_of_lt (by omega), or_mul_two_pow _ _ hlo]

theorem new_spec (h l : Std.U128) :
    math.u256_math.U256Muldiv.new h l ⦃ w => val256 w = h.val * 2^128 + l.val ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec
  simp [val256]
  have hl : l.val = l.val % 2^64 + 2^64 * (l.val / 2^64) := (Nat.mod_add_div l.val (2^64)).symm
  have hh : h.val = h.val % 2^64 + 2^64 * (h.val / 2^64) := (Nat.mod_add_div h.val (2^64)).symm
  nlinarith [hl, hh]

set_option maxHeartbeats 1000000 in
theorem mul_u256_spec (a b : Std.U128) :
    math.u256_math.mul_u256 a b ⦃ w => val256 w = a.val * b.val ⦄ := by
  unfold math.u256_math.mul_u256
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec
  · have haB : a.val < 2^128 := a.hBounds
    have hbB : b.val < 2^128 := b.hBounds
    have h1 : i.val < 2^64 := by omega
    have h2 : i2.val < 2^64 := by omega
    simp only [U128.max_eq]
    nlinarith [Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2)]
  · have haB : a.val < 2^128 := a.hBounds
    have hbB : b.val < 2^128 := b.hBounds
    have h1 : i3.val < 2^64 := by omega
    have h2 : i1.val < 2^64 := by omega
    simp only [U128.max_eq]
    nlinarith [Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2)]
  · have haB : a.val < 2^128 := a.hBounds
    have hbB : b.val < 2^128 := b.hBounds
    have h1 : i3.val < 2^64 := by omega
    have h2 : i2.val < 2^64 := by omega
    simp only [U128.max_eq]
    nlinarith [Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2)]
  · have haB : a.val < 2^128 := a.hBounds
    have hbB : b.val < 2^128 := b.hBounds
    have h1 : i3.val < 2^64 := by omega
    have h2 : i2.val < 2^64 := by omega
    have hc0B : c0.val < 2^128 := c0.hBounds
    have hi4 : i4.val < 2^64 := by omega
    have hi5 : i5.val < 2^64 := by omega
    have hi7 : i7.val < 2^64 := by omega
    have h3 : i11.val ≤ 2 := by omega
    simp only [U128.max_eq]
    have hm : i3.val * i2.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    norm_num at hm
    omega
  · have haB : a.val < 2^128 := a.hBounds
    have hbB : b.val < 2^128 := b.hBounds
    have h1 : i3.val < 2^64 := by omega
    have h2 : i2.val < 2^64 := by omega
    have hc0B : c0.val < 2^128 := c0.hBounds
    have hi4 : i4.val < 2^64 := by omega
    have hi5 : i5.val < 2^64 := by omega
    have hi7 : i7.val < 2^64 := by omega
    have h3 : i11.val ≤ 2 := by omega
    have h4 : i.val < 2^64 := by omega
    have h5 : a1.val ≤ (2^64 - 1) * (2^64 - 1) := by
      rw [a1_post]; exact Nat.mul_le_mul (by omega) (by omega)
    have h6 : i13.val ≤ 2^64 - 2 := by omega
    simp only [U128.max_eq]
    have hm : i3.val * i2.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    norm_num at hm
    omega
  · have haB : a.val < 2^128 := a.hBounds
    have hbB : b.val < 2^128 := b.hBounds
    have h1 : i3.val < 2^64 := by omega
    have h2 : i2.val < 2^64 := by omega
    have hc0B : c0.val < 2^128 := c0.hBounds
    have hi4 : i4.val < 2^64 := by omega
    have hi5 : i5.val < 2^64 := by omega
    have hi7 : i7.val < 2^64 := by omega
    have h3 : i11.val ≤ 2 := by omega
    have h4 : i.val < 2^64 := by omega
    have h5 : a1.val ≤ (2^64 - 1) * (2^64 - 1) := by
      rw [a1_post]; exact Nat.mul_le_mul (by omega) (by omega)
    have h6 : i13.val ≤ 2^64 - 2 := by omega
    have h7 : b0.val ≤ (2^64 - 1) * (2^64 - 1) := by
      rw [b0_post]; exact Nat.mul_le_mul (by omega) (by omega)
    have h8 : i15.val ≤ 2^64 - 2 := by omega
    simp only [U128.max_eq]
    have hm : i3.val * i2.val ≤ (2^64 - 1) * (2^64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    norm_num at hm
    omega
  · have ha : a.val = i.val + 2^64 * i3.val := by
      have := (Nat.mod_add_div a.val (2^64)).symm; omega
    have hb : b.val = i1.val + 2^64 * i2.val := by
      have := (Nat.mod_add_div b.val (2^64)).symm; omega
    have hc0 : c0.val = i9.val + 2^64 * i4.val := by
      have := (Nat.mod_add_div c0.val (2^64)).symm; omega
    have ha1 : a1.val = i5.val + 2^64 * i13.val := by
      have := (Nat.mod_add_div a1.val (2^64)).symm; omega
    have hb0 : b0.val = i7.val + 2^64 * i15.val := by
      have := (Nat.mod_add_div b0.val (2^64)).symm; omega
    have hc1 : c1.val = i8.val + 2^64 * i11.val := by
      have := (Nat.mod_add_div c1.val (2^64)).symm; omega
    have hab : a.val * b.val = (i.val + 2^64 * i3.val) * (i1.val + 2^64 * i2.val) := by
      rw [ha, hb]
    nlinarith [hab, hc0, ha1, hb0, hc1]

def word (w : math.u256_math.U256Muldiv) (i : Nat) : Nat :=
  (w.items.val.getD i 0#u64).val

theorem val256_eq (w : math.u256_math.U256Muldiv) :
    val256 w = word w 0 + word w 1 * 2^64 + word w 2 * 2^128 + word w 3 * 2^192 := rfl

theorem word_lt (w : math.u256_math.U256Muldiv) (i : Nat) : word w i < 2^64 :=
  (w.items.val.getD i 0#u64).hBounds

theorem val256_lt (w : math.u256_math.U256Muldiv) : val256 w < 2^256 := by
  rw [val256_eq]
  have h0 := word_lt w 0; have h1 := word_lt w 1
  have h2 := word_lt w 2; have h3 := word_lt w 3
  nlinarith

theorem copy_spec (w : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.copy w ⦃ w' => w' = w ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec
  simp_all [Array.from_slice, Array.to_slice]

theorem update_word_items (w : math.u256_math.U256Muldiv) (i : Std.Usize)
    (v : Std.U64) (hi : i.val < 4) :
    math.u256_math.U256Muldiv.update_word w i v
      ⦃ w' => w'.items.val = w.items.val.set i.val v ⦄ := by
  unfold math.u256_math.U256Muldiv.update_word
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_copy_spec := @copy_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_copy_spec

theorem items_eq (w : math.u256_math.U256Muldiv) :
    ∃ a b c d : Std.U64, w.items.val = [a, b, c, d] := by
  have h := w.items.property
  match hl : w.items.val with
  | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
  | [] => simp [hl] at h
  | [_] => simp [hl] at h
  | [_, _] => simp [hl] at h
  | [_, _, _] => simp [hl] at h
  | _ :: _ :: _ :: _ :: _ :: _ => simp [hl] at h

theorem word_of_items_set {w w' : math.u256_math.U256Muldiv} {k : Nat} {v : Std.U64}
    (h : w'.items.val = w.items.val.set k v) (hk : k < 4) (j : Nat) (hj : j < 4) :
    word w' j = if j = k then v.val else word w j := by
  obtain ⟨a, b, c, d, hl⟩ := items_eq w
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    simp [word, h, hl]

theorem val256_of_words {w : math.u256_math.U256Muldiv} {a b c d : Nat}
    (h0 : word w 0 = a) (h1 : word w 1 = b) (h2 : word w 2 = c) (h3 : word w 3 = d) :
    val256 w = a + b * 2^64 + c * 2^128 + d * 2^192 := by
  rw [val256_eq, h0, h1, h2, h3]

theorem shift_word_right_loop_spec (w : math.u256_math.U256Muldiv)
    (iter : core.ops.range.Range Std.Usize) (result : math.u256_math.U256Muldiv)
    (hend : iter.end.val = 3) (hstart : iter.start.val ≤ 3)
    (hinv : ∀ j, j < 4 → word result j =
      if j < iter.start.val then word w (j + 1) else 0) :
    math.u256_math.U256Muldiv.shift_word_right_loop iter w result
      ⦃ w' => val256 w' = val256 w / 2^64 ∧ ∀ j, j < 4 →
        word w' j = if j < 3 then word w (j + 1) else 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right_loop
  apply loop.spec_decr_nat
    (measure := fun p : core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv =>
      3 - p.1.start.val)
    (inv := fun p : core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv =>
      p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      ∀ j, j < 4 → word p.2 j = if j < p.1.start.val then word w (j + 1) else 0)
    (post := fun w' => val256 w' = val256 w / 2^64 ∧ ∀ j, j < 4 →
      word w' j = if j < 3 then word w (j + 1) else 0)
  · rintro ⟨iter, result⟩ ⟨hend, hstart, hinv⟩
    simp only [] at hend hstart hinv
    unfold math.u256_math.U256Muldiv.shift_word_right_loop.body
    have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_copy_spec _sp_update_word_items
    · have hstart3 : iter.start.val = 3 := by
        by_cases h : iter.start.val < iter.end.val
        · simp [h] at o_post
          simp_all
        · omega
      have hw0 := hinv 0 (by norm_num)
      have hw1 := hinv 1 (by norm_num)
      have hw2 := hinv 2 (by norm_num)
      have hw3 := hinv 3 (by norm_num)
      simp [hstart3] at hw0 hw1 hw2 hw3
      refine ⟨?_, fun j hj => by
        have := hinv j hj
        simp [hstart3] at this
        exact this⟩
      rw [val256_of_words hw0 hw1 hw2 hw3, val256_eq]
      have hb0 := word_lt w 0
      omega
    · have hlt : iter.start.val < iter.end.val := by
        by_contra h
        simp [h] at o_post
        simp_all
      simp [hlt] at o_post
      obtain ⟨rfl, hiter1⟩ := o_post
      rename_i hsome
      obtain rfl : i = iter.start := Option.some.inj hsome.symm
      have hend1 : iter1.end.val = 3 := by rw [o_post1]; exact hend
      have hi3 : iter.start.val < 3 := by omega
      have ha : ({ items := a } : math.u256_math.U256Muldiv).items.val =
          result.items.val.set iter.start.val i2 := by simp [a_post]
      have hi2 : i2.val = word w (iter.start.val + 1) := by
        simp [word, i2_post, i1_post, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show iter.start.val + 1 < w.items.val.length by
            simp [w.items.property]; omega)]
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro j hj
      rw [word_of_items_set ha (by omega) j hj]
      by_cases hji : j = iter.start.val
      · simp [hji, hiter1, hi2]
      · have := hinv j hj
        simp [hji, hiter1] at this ⊢
        split_ifs at this ⊢ <;> omega
  · exact ⟨hend, hstart, hinv⟩

theorem or_add_mul_pow (x y n : Nat) (hx : x < 2^n) :
    x ||| (y * 2^n) = x + y * 2^n := by
  have h1 : (x ||| (y * 2^n)) / 2^n = y := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hxf : x.testBit (i + n) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_div_two_pow (n := n) _ i, Nat.testBit_or, Nat.testBit_mul_two_pow, hxf]
    simp
  have h2 : (x ||| (y * 2^n)) % 2^n = x := by
    rw [Nat.or_mod_two_pow, Nat.mul_mod_left, Nat.mod_eq_of_lt hx]
    simp
  have h3 := Nat.div_add_mod (x ||| (y * 2^n)) (2^n)
  rw [h1, h2] at h3
  rw [Nat.mul_comm (2^n) y] at h3
  omega

theorem shift_word_right_spec (w : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_word_right w
      ⦃ w' => val256 w' = val256 w / 2^64 ∧ ∀ j, j < 4 →
        word w' j = if j < 3 then word w (j + 1) else 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_copy_spec _sp_update_word_items
  · unfold math.u256_math.NUM_WORDS; simp
  · apply shift_word_right_loop_spec
    · show i.val = 3
      simp [math.u256_math.NUM_WORDS] at i_post; omega
    · show (0#usize).val ≤ 3; simp
    · intro j hj
      simp
      have hval : val256 result = 0 := by omega
      rw [val256_eq] at hval
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> omega

theorem shift_right_loop1_spec (w : math.u256_math.U256Muldiv)
    (iter : core.ops.range.Range Std.Usize) (shift : Std.U32)
    (result : math.u256_math.U256Muldiv)
    (hshift : shift.val = 32) (hend : iter.end.val = 3) (hstart : iter.start.val ≤ 3)
    (hinv : ∀ j, j < 4 → word result j =
      if j < iter.start.val then ((val256 w / 2^32) / 2^(64 * j)) % 2^64
      else word w j) :
    math.u256_math.U256Muldiv.shift_right_loop1 iter shift result
      ⦃ w' => ∀ j, j < 4 → word w' j =
        if j < 3 then ((val256 w / 2^32) / 2^(64 * j)) % 2^64 else word w j ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat
    (measure := fun p : core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv =>
      3 - p.1.start.val)
    (inv := fun p : core.ops.range.Range Std.Usize × math.u256_math.U256Muldiv =>
      p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      ∀ j, j < 4 → word p.2 j =
        if j < p.1.start.val then ((val256 w / 2^32) / 2^(64 * j)) % 2^64
        else word w j)
    (post := fun w' => ∀ j, j < 4 → word w' j =
      if j < 3 then ((val256 w / 2^32) / 2^(64 * j)) % 2^64 else word w j)
  · rintro ⟨iter, result⟩ ⟨hend, hstart, hinv⟩
    simp only [] at hend hstart hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop1.body
    have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    have _sp_shift_word_right_spec := @shift_word_right_spec
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec
    · simp [math.u256_math.U64_RESOLUTION]
      omega
    · simp [math.u256_math.U64_RESOLUTION] at i5_post
      omega
    · have hlt : iter.start.val < iter.end.val := by
        by_contra h
        simp [h] at o_post
        simp_all
      simp [hlt] at o_post
      obtain ⟨rfl, hiter1⟩ := o_post
      rename_i hsome
      obtain rfl : i = iter.start := Option.some.inj hsome.symm
      have hend1 : iter1.end.val = 3 := by rw [o_post1]; exact hend
      have hi3 : iter.start.val < 3 := by omega
      have ha : ({ items := a } : math.u256_math.U256Muldiv).items.val =
          result.items.val.set iter.start.val i7 := by simp [a_post]
      have hword_i : i1.val = word w iter.start.val := by
        have h1 : i1.val = word result iter.start.val := by
          simp [word, i1_post, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show iter.start.val < result.items.val.length by
              simp [result.items.property]; omega)]
        rw [h1, hinv _ (by omega)]
        simp
      have hword_i4 : i4.val = word w (iter.start.val + 1) := by
        have h1 : i4.val = word result (iter.start.val + 1) := by
          simp [word, i4_post, i3_post, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show iter.start.val + 1 < result.items.val.length by
              simp [result.items.property]; omega)]
        rw [h1, hinv _ (by omega)]
        simp
      have hi7 : i7.val = ((val256 w / 2^32) / 2^(64 * iter.start.val)) % 2^64 := by
        simp at i7_post
        rw [hshift, Nat.shiftRight_eq_div_pow] at i2_post
        simp [math.u256_math.U64_RESOLUTION, hshift] at i5_post
        rw [i5_post, Nat.shiftLeft_eq] at i6_post
        simp only [U64.size, U64.numBits, UScalarTy.U64_numBits_eq] at i6_post
        rw [i7_post, i2_post, i6_post, hword_i, hword_i4]
        have hmod : (word w (iter.start.val + 1) * 2^32) % 2^64 =
            (word w (iter.start.val + 1) % 2^32) * 2^32 := by omega
        rw [hmod, or_add_mul_pow _ _ 32 (by have := word_lt w iter.start.val; omega)]
        have hb0 := word_lt w 0
        have hb1 := word_lt w 1
        have hb2 := word_lt w 2
        have hb3 := word_lt w 3
        rcases (by omega : iter.start.val = 0 ∨ iter.start.val = 1 ∨
            iter.start.val = 2) with h | h | h <;> rw [h] <;>
          simp [val256_eq] <;> omega
      refine ⟨hend1, by omega, ?_, by omega⟩
      intro j hj
      rw [word_of_items_set ha (by omega) j hj]
      by_cases hji : j = iter.start.val
      · simp [hji, hiter1, hi7]
      · have := hinv j hj
        simp [hji, hiter1] at this ⊢
        split_ifs at this ⊢ <;> omega
  · exact ⟨hend, hstart, hinv⟩

theorem shift_right_loop0_spec (w : math.u256_math.U256Muldiv)
    (shift : Std.U32) (result : math.u256_math.U256Muldiv)
    (hinv : (shift.val = 96 ∧ result = w) ∨
      (shift.val = 32 ∧ val256 result = val256 w / 2^64 ∧
        ∀ j, j < 4 → word result j = if j < 3 then word w (j + 1) else 0)) :
    math.u256_math.U256Muldiv.shift_right_loop0 shift result
      ⦃ p => p.1.val = 32 ∧ val256 p.2 = val256 w / 2^64 ∧
        ∀ j, j < 4 → word p.2 j = if j < 3 then word w (j + 1) else 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  apply loop.spec_decr_nat
    (measure := fun p : Std.U32 × math.u256_math.U256Muldiv => p.1.val)
    (inv := fun p : Std.U32 × math.u256_math.U256Muldiv =>
      (p.1.val = 96 ∧ p.2 = w) ∨
      (p.1.val = 32 ∧ val256 p.2 = val256 w / 2^64 ∧
        ∀ j, j < 4 → word p.2 j = if j < 3 then word w (j + 1) else 0))
    (post := fun p : Std.U32 × math.u256_math.U256Muldiv =>
      p.1.val = 32 ∧ val256 p.2 = val256 w / 2^64 ∧
      ∀ j, j < 4 → word p.2 j = if j < 3 then word w (j + 1) else 0)
  · rintro ⟨shift, result⟩ hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop0.body
    have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    have _sp_shift_word_right_spec := @shift_word_right_spec
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec
    · rcases hinv with ⟨hshift, rfl⟩ | ⟨hshift, hval, hwords⟩
      · show ((shift_amount1.val = 96 ∧ result1 = result) ∨
            (shift_amount1.val = 32 ∧ val256 result1 = val256 result / 2^64 ∧
              ∀ j, j < 4 → word result1 j = if j < 3 then word result (j + 1) else 0)) ∧
            shift_amount1.val < shift.val
        refine ⟨Or.inr ⟨?_, result1_post, result1_post1⟩, ?_⟩
        · have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
            unfold math.u256_math.U64_RESOLUTION; rfl
          have hs : shift.val = 96 := hshift
          omega
        · have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
            unfold math.u256_math.U64_RESOLUTION; rfl
          have hs : shift.val = 96 := hshift
          omega
      · rename_i hge
        exfalso
        have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
          unfold math.u256_math.U64_RESOLUTION; rfl
        scalar_tac
    · rcases hinv with ⟨hshift, rfl⟩ | ⟨hshift, hval, hwords⟩
      · rename_i hnge
        exfalso
        have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
          unfold math.u256_math.U64_RESOLUTION; rfl
        scalar_tac
      · exact ⟨hshift, hval, hwords⟩
  · exact hinv

theorem rev_next_spec
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) iter
    ⦃ (o : Option Std.Usize)
      (iter1 : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) =>
      if iter.iter.start.val < iter.iter.end.val then
        ∃ i, o = some i ∧ i.val = iter.iter.end.val - 1 ∧
          iter1.iter.start = iter.iter.start ∧
          iter1.iter.end.val = iter.iter.end.val - 1
      else o = none ∧ iter1 = iter ⦄ := by
  by_cases h : iter.iter.start.val < iter.iter.end.val
  · simp only [h, ↓reduceIte]
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    change (do
      let (o, it) ← core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
        core.iter.range.StepUsize iter.iter
      ok (o, ({ iter := it } : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)))) ⦃ (o : Option Std.Usize) (iter1 : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) =>
      ∃ i, o = some i ∧ i.val = iter.iter.end.val - 1 ∧
        iter1.iter.start = iter.iter.start ∧
        iter1.iter.end.val = iter.iter.end.val - 1 ⦄
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp [core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt, h,
      core.iter.range.UScalarStep.backward_checked]
    simp [show 1 ≤ iter.iter.end.val by omega]
  · simp only [h, ↓reduceIte]
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    change (do
      let (o, it) ← core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
        core.iter.range.StepUsize iter.iter
      ok (o, ({ iter := it } : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)))) ⦃ (o : Option Std.Usize) (iter1 : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) => o = none ∧ iter1 = iter ⦄
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp [core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt, h]

set_option maxRecDepth 1000000 in
theorem num_words_loop_spec (w : math.u256_math.U256Muldiv)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val ≤ 4)
    (hinv : ∀ j, iter.iter.end.val ≤ j → j < 4 → word w j = 0) :
    math.u256_math.U256Muldiv.num_words_loop iter w.items
      ⦃ n => n.val ≤ 4 ∧ (∀ j, n.val ≤ j → j < 4 → word w j = 0) ∧
        (n.val = 0 ∨ word w (n.val - 1) ≠ 0) ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words_loop
  apply loop.spec_decr_nat
    (measure := fun iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) =>
      iter.iter.end.val)
    (inv := fun iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) =>
      iter.iter.start.val = 0 ∧ iter.iter.end.val ≤ 4 ∧
      ∀ j, iter.iter.end.val ≤ j → j < 4 → word w j = 0)
    (post := fun n : Std.Usize => n.val ≤ 4 ∧
      (∀ j, n.val ≤ j → j < 4 → word w j = 0) ∧
      (n.val = 0 ∨ word w (n.val - 1) ≠ 0))
  · intro iter hinv
    unfold math.u256_math.U256Muldiv.num_words_loop.body
    have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    have _sp_shift_word_right_spec := @shift_word_right_spec
    have _sp_rev_next_spec := @rev_next_spec
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_rev_next_spec
    · by_cases hlt : iter.iter.start.val < iter.iter.end.val
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨i, ho, -⟩ := o_post
        simp_all
      · have hend0 : iter.iter.end.val = 0 := by
          have h0 := hinv.1
          omega
        refine ⟨by decide, ?_, Or.inl rfl⟩
        intro j hj hj4
        exact hinv.2.2 j (by omega) hj4
    · by_cases hlt : iter.iter.start.val < iter.iter.end.val
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨i', ho, hi, hstart1, hend1⟩ := o_post
        have hii : i = i' := by simp_all
        subst hii
        have hlen : w.items.length = 4 := w.items.property
        rw [hlen]
        have hle := hinv.2.1
        omega
      · simp only [hlt, ↓reduceIte] at o_post
        simp_all
    · by_cases hlt : iter.iter.start.val < iter.iter.end.val
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨i', ho, hi, hstart1, hend1⟩ := o_post
        have hii : i = i' := by simp_all
        subst hii
        have hle := hinv.2.1
        have hi3 : i.val ≤ 3 := by omega
        scalar_tac
      · simp only [hlt, ↓reduceIte] at o_post
        simp_all
    · by_cases hlt : iter.iter.start.val < iter.iter.end.val
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨i', ho, hi, hstart1, hend1⟩ := o_post
        have hii : i = i' := by simp_all
        subst hii
        have hle := hinv.2.1
        have hi2 : i2.val = iter.iter.end.val := by
          rw [i2_post]
          omega
        have hlen : w.items.val.length = 4 := w.items.property
        have hword : word w i.val = i1.val := by
          have hlt4 : i.val < w.items.val.length := by omega
          unfold word
          rw [List.getD_eq_getElem (l := w.items.val) (d := 0#u64) hlt4, ← i1_post]
        have hne : i1.val ≠ 0 := by
          rename_i hbne
          simp only [bne_iff_ne, ne_eq] at hbne
          intro h0
          apply hbne
          exact UScalar.eq_of_val_eq h0
        refine ⟨by omega, ?_, Or.inr ?_⟩
        · intro j hj hj4
          exact hinv.2.2 j (by omega) hj4
        · have hsub : i2.val - 1 = i.val := by omega
          rw [hsub, hword]
          exact hne
      · simp only [hlt, ↓reduceIte] at o_post
        simp_all
    · by_cases hlt : iter.iter.start.val < iter.iter.end.val
      · simp only [hlt, ↓reduceIte] at o_post
        obtain ⟨i', ho, hi, hstart1, hend1⟩ := o_post
        have hii : i = i' := by simp_all
        subst hii
        have hle := hinv.2.1
        have hlen : w.items.val.length = 4 := w.items.property
        have hword : word w i.val = i1.val := by
          have hlt4 : i.val < w.items.val.length := by omega
          unfold word
          rw [List.getD_eq_getElem (l := w.items.val) (d := 0#u64) hlt4, ← i1_post]
        have hzero : i1.val = 0 := by simp_all
        refine ⟨?_, by omega, ?_, by omega⟩
        · rw [hstart1]
          exact hinv.1
        · intro j hj hj4
          by_cases hji : j = i.val
          · subst hji
            rw [hword, hzero]
          · exact hinv.2.2 j (by omega) hj4
      · simp only [hlt, ↓reduceIte] at o_post
        simp_all
  · exact ⟨hstart, hend, hinv⟩


theorem num_words_spec (w : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.num_words w
      ⦃ n => n.val ≤ 4 ∧ (∀ j, n.val ≤ j → j < 4 → word w j = 0) ∧
        (n.val = 0 ∨ word w (n.val - 1) ≠ 0) ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec
  apply num_words_loop_spec <;> simp_all

theorem try_into_u128_spec (w : math.u256_math.U256Muldiv)
    (h : val256 w < 2^128) :
    math.u256_math.U256Muldiv.try_into_u128 w
      ⦃ r => ∃ x, r = core.result.Result.Ok x ∧ x.val = val256 w ⦄ := by
  unfold math.u256_math.U256Muldiv.try_into_u128
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec
  · exfalso
    rename_i hgt
    have hv := val256_eq w
    have hle := i_post
    have hwords := i_post1
    have hne := i_post2
    have hgt' : 2 < i.val := hgt
    rcases hne with h0 | hne
    · omega
    · have hw2 : word w 2 = 0 := by
        by_contra hc
        have : 1 ≤ word w 2 := Nat.pos_of_ne_zero hc
        nlinarith [hv, h]
      have hw3 : word w 3 = 0 := by
        by_contra hc
        have : 1 ≤ word w 3 := Nat.pos_of_ne_zero hc
        nlinarith [hv, h]
      rcases (by omega : i.val = 3 ∨ i.val = 4) with hi | hi <;> rw [hi] at hne <;>
        simp [hw2, hw3] at hne
  · have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
      unfold math.u256_math.U64_RESOLUTION; rfl
    omega
  · refine ⟨i6, rfl, ?_⟩
    have hv := val256_eq w
    have hle : i.val ≤ 2 := by
      rename_i hngt
      have : ¬ 2 < i.val := by scalar_tac
      omega
    have hw2 : word w 2 = 0 := i_post1 2 hle (by norm_num)
    have hw3 : word w 3 = 0 := i_post1 3 (by omega) (by norm_num)
    have hword1 : i1.val = word w 1 := by
      rw [i1_post]
      unfold word
      rw [List.getD_eq_getElem (l := w.items.val) (d := 0#u64)
        (by have hlen : w.items.val.length = 4 := w.items.property; omega)]
    have hword0 : i4.val = word w 0 := by
      rw [i4_post]
      unfold word
      rw [List.getD_eq_getElem (l := w.items.val) (d := 0#u64)
        (by have hlen : w.items.val.length = 4 := w.items.property; omega)]
    have hi2 : i2.val = word w 1 := by
      rw [i2_post]
      simp [hword1]
    have hi5 : i5.val = word w 0 := by
      rw [i5_post]
      simp [hword0]
    have hi3 : i3.val = word w 1 * 2^64 := by
      have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
        unfold math.u256_math.U64_RESOLUTION; rfl
      rw [i3_post, hi2, hres, Nat.shiftLeft_eq]
      have hb := word_lt w 1
      simp only [U128.size, U128.numBits, UScalarTy.U128_numBits_eq]
      omega
    have hi6 : i6.val = word w 1 * 2^64 + word w 0 := by
      rw [i6_post]
      change i3.val ||| i5.val = word w 1 * 2^64 + word w 0
      rw [hi3, hi5]
      exact or_mul_two_pow _ _ (word_lt w 0)
    rw [hi6, hv, hw2, hw3]
    ring

theorem shift_right_96_spec (w : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right w 96#u32
      ⦃ w' => val256 w' = val256 w / 2^96 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  have _sp_try_into_u128_spec := @try_into_u128_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec
  · exact w
  · have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
      unfold math.u256_math.U64_RESOLUTION; rfl
    have hi : i.val = 4 := by
      rw [i_post]
      simp [math.u256_math.NUM_WORDS]
    scalar_tac
  · exfalso
    rename_i hge
    have hres : math.u256_math.U64_RESOLUTION.val = 64 := by
      unfold math.u256_math.U64_RESOLUTION; rfl
    have hi : i.val = 4 := by
      rw [i_post]
      simp [math.u256_math.NUM_WORDS]
    scalar_tac
  · exact Or.inl ⟨rfl, result_post⟩
  · have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_mul_u256_spec := @mul_u256_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    have _sp_shift_word_right_spec := @shift_word_right_spec
    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
    have _sp_rev_next_spec := @rev_next_spec
    have _sp_num_words_spec := @num_words_spec
    have _sp_try_into_u128_spec := @try_into_u128_spec
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec
    · exact result1
    · simp [math.u256_math.NUM_WORDS] at i2_post ⊢
      omega
    · intro j hj
      simp
    · have _sp_lo_u128_spec := @lo_u128_spec
      have _sp_hi_u128_spec := @hi_u128_spec
      have _sp_u64_max_spec := @u64_max_spec
      have _sp_lo_spec := @lo_spec
      have _sp_hi_spec := @hi_spec
      have _sp_hi_lo_spec := @hi_lo_spec
      have _sp_new_spec := @new_spec
      have _sp_mul_u256_spec := @mul_u256_spec
      have _sp_copy_spec := @copy_spec
      have _sp_update_word_items := @update_word_items
      have _sp_shift_word_right_spec := @shift_word_right_spec
      have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
      have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
      have _sp_rev_next_spec := @rev_next_spec
      have _sp_num_words_spec := @num_words_spec
      have _sp_try_into_u128_spec := @try_into_u128_spec
      step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec
      have hval1 : val256 result1 = val256 w / 2^64 := shift_amount1_post1
      have hwords1 := shift_amount1_post2
      have hlt : val256 result1 < 2^192 := by
        rw [hval1]
        have := val256_lt w
        omega
      have hw3 : i3.val = 0 := by
        have h1 : i3.val = word result2 3 := by
          rw [i3_post]
          unfold word
          rw [List.getD_eq_getElem (l := result2.items.val) (d := 0#u64)
            (by have hlen : result2.items.val.length = 4 := result2.items.property; omega)]
        rw [h1, result2_post 3 (by norm_num)]
        simp [hwords1 3 (by norm_num)]
      have hi4 : i4.val = 0 := by
        rw [i4_post, hw3]
        simp
      have hfinal : ∀ j, j < 4 → word { items := a } j =
          if j < 3 then ((val256 result1 / 2^32) / 2^(64 * j)) % 2^64 else 0 := by
        intro j hj
        have ha : ({ items := a } : math.u256_math.U256Muldiv).items.val =
            result2.items.val.set 3 i4 := by simp [a_post, Array.set]
        have hset := word_of_items_set (w := result2) (w' := { items := a })
          (k := 3) (v := i4) ha (by norm_num) j hj
        rw [hset]
        by_cases hj3 : j = 3
        · simp [hj3, hi4]
        · have hjlt : j < 3 := by omega
          simp [hj3, hjlt, result2_post j hj]
      rw [val256_of_words (hfinal 0 (by norm_num)) (hfinal 1 (by norm_num))
        (hfinal 2 (by norm_num)) (hfinal 3 (by norm_num))]
      simp only [show (0:Nat) < 3 by norm_num, show (1:Nat) < 3 by norm_num,
        show (2:Nat) < 3 by norm_num, show ¬ (3:Nat) < 3 by norm_num, ↓reduceIte]
      have hy : val256 result1 / 2^32 < 2^160 := by omega
      have hdecomp : val256 result1 / 2^32 =
          (val256 result1 / 2^32) % 2^64 +
          ((val256 result1 / 2^32) / 2^64) % 2^64 * 2^64 +
          ((val256 result1 / 2^32) / 2^128) % 2^64 * 2^128 := by omega
      norm_num only [Nat.reduceMul, Nat.reducePow]
      simp only [Nat.div_one, add_zero]
      omega

theorem mul_shift_96_spec (a b : Std.U128)
    (h : (a.val * b.val) / 2^96 < 2^128) :
    math.tick_math.mul_shift_96 a b
      ⦃ r => r.val = (a.val * b.val) / 2^96 ⦄ := by
  unfold math.tick_math.mul_shift_96
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  have _sp_try_into_u128_spec := @try_into_u128_spec
  have _sp_shift_right_96_spec := @shift_right_96_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec
def cPos : Nat → Nat
  | 0 => 79232123823359799118286999567
  | 1 => 79236085330515764027303304731
  | 2 => 79244008939048815603706035061
  | 3 => 79259858533276714757314932305
  | 4 => 79291567232598584799939703904
  | 5 => 79355022692464371645785046466
  | 6 => 79482085999252804386437311141
  | 7 => 79736823300114093921829183326
  | 8 => 80248749790819932309965073892
  | 9 => 81282483887344747381513967011
  | 10 => 83390072131320151908154831281
  | 11 => 87770609709833776024991924138
  | 12 => 97234110755111693312479820773
  | 13 => 119332217159966728226237229890
  | 14 => 179736315981702064433883588727
  | 15 => 407748233172238350107850275304
  | 16 => 2098478828474011932436660412517
  | 17 => 55581415166113811149459800483533
  | 18 => 38992368544603139932233054999993551
  | _ => 0
def cNeg : Nat → Nat
  | 0 => 18445821805675392311
  | 1 => 18444899583751176498
  | 2 => 18443055278223354162
  | 3 => 18439367220385604838
  | 4 => 18431993317065449817
  | 5 => 18417254355718160513
  | 6 => 18387811781193591352
  | 7 => 18329067761203520168
  | 8 => 18212142134806087854
  | 9 => 17980523815641551639
  | 10 => 17526086738831147013
  | 11 => 16651378430235024244
  | 12 => 15030750278693429944
  | 13 => 12247334978882834399
  | 14 => 8131365268884726200
  | 15 => 3584323654723342297
  | 16 => 696457651847595233
  | 17 => 26294789957452057
  | 18 => 37481735321082
  | _ => 0

def ratioPos : Nat → Nat → Nat
  | 0, n => if n.testBit 0 then cPos 0 else 2^96
  | s + 1, n => if n.testBit (s + 1) then ratioPos s n * cPos (s + 1) / 2^96
      else ratioPos s n

def ratioNeg : Nat → Nat → Nat
  | 0, n => if n.testBit 0 then cNeg 0 else 2^64
  | s + 1, n => if n.testBit (s + 1) then ratioNeg s n * cNeg (s + 1) / 2^64
      else ratioNeg s n

def pricePos (n : Nat) : Nat := ratioPos 18 n / 2^32
def priceNeg (n : Nat) : Nat := ratioNeg 18 n

theorem cPos_ge {k : Nat} (hk : k ≤ 18) : 2^96 ≤ cPos k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cNeg_le {k : Nat} (hk : k ≤ 18) : cNeg k ≤ 2^64 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ratioPos_congr {s n m : Nat}
    (h : ∀ j, j ≤ s → n.testBit j = m.testBit j) :
    ratioPos s n = ratioPos s m := by
  induction s with
  | zero => simp [ratioPos, h 0 (by norm_num)]
  | succ s ih =>
    have ih' := ih (fun j hj => h j (by omega))
    simp [ratioPos, h (s + 1) (by omega), ih']

theorem ratioNeg_congr {s n m : Nat}
    (h : ∀ j, j ≤ s → n.testBit j = m.testBit j) :
    ratioNeg s n = ratioNeg s m := by
  induction s with
  | zero => simp [ratioNeg, h 0 (by norm_num)]
  | succ s ih =>
    have ih' := ih (fun j hj => h j (by omega))
    simp [ratioNeg, h (s + 1) (by omega), ih']

theorem ratioPos_ge {s n : Nat} (hs : s ≤ 18) : 2^96 ≤ ratioPos s n := by
  induction s with
  | zero =>
    simp only [ratioPos]
    split
    · exact cPos_ge (by norm_num)
    · exact le_rfl
  | succ s ih =>
    have ih' := ih (by omega)
    simp only [ratioPos]
    split
    · apply Nat.le_div_iff_mul_le (by positivity : 0 < 2^96) |>.mpr
      exact Nat.mul_le_mul ih' (cPos_ge (by omega))
    · exact ih'

theorem ratioNeg_le {s n : Nat} (hs : s ≤ 18) : ratioNeg s n ≤ 2^64 := by
  induction s with
  | zero =>
    simp only [ratioNeg]
    split
    · exact cNeg_le (by norm_num)
    · exact le_rfl
  | succ s ih =>
    have ih' := ih (by omega)
    simp only [ratioNeg]
    split
    · apply Nat.div_le_iff_le_mul (by positivity : 0 < 2^64) |>.mpr
      have hmul := Nat.mul_le_mul ih' (cNeg_le (by omega))
      omega
    · exact ih'

theorem ratioPos_stage_mono {s n : Nat} (hs : s < 18) :
    ratioPos s n ≤ ratioPos (s + 1) n := by
  simp only [ratioPos]
  split
  · apply Nat.le_div_iff_mul_le (by positivity : 0 < 2^96) |>.mpr
    exact Nat.mul_le_mul_left _ (cPos_ge (by omega))
  · exact le_rfl

theorem ratioPos_mono_stage {s t n : Nat} (hst : s ≤ t) (ht : t ≤ 18) :
    ratioPos s n ≤ ratioPos t n := by
  induction t with
  | zero => simp at hst; subst hst; exact le_rfl
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega))
        (ratioPos_stage_mono (by omega))

theorem gap_preserve {x y c g : Nat} (h : x + g ≤ y) (hc : 2^96 ≤ c) :
    x * c / 2^96 + g ≤ y * c / 2^96 := by
  have h1 : x * c + g * 2^96 ≤ y * c := by
    calc x * c + g * 2^96 ≤ x * c + g * c := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left g hc) _
      _ = (x + g) * c := by ring
      _ ≤ y * c := Nat.mul_le_mul_right c h
  have h2 : (x * c + g * 2^96) / 2^96 ≤ y * c / 2^96 :=
    Nat.div_le_div_right h1
  rw [mul_comm g (2^96), Nat.add_mul_div_left _ _ (by positivity : 0 < 2^96)] at h2
  exact h2

theorem testBit_eq_decide (n j : Nat) :
    n.testBit j = decide ((n / 2^j) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hx : (n / 2^j) % 2 = 1 <;> simp [hx]

theorem exists_trailing {n : Nat} (hn : 0 < n) :
    ∃ k h, n = (2 * h + 1) * 2^k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hodd : Odd n
    · obtain ⟨h, rfl⟩ := hodd
      exact ⟨0, h, by simp⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by
        refine ⟨n / 2, ?_⟩
        have h1 := Nat.div_add_mod n 2
        have h2 := Nat.mod_lt n (by norm_num : 0 < 2)
        rw [Nat.odd_iff] at hodd
        omega
      have hm : 0 < m := by omega
      obtain ⟨k, h, hk⟩ := ih m (by omega) hm
      refine ⟨k + 1, h, ?_⟩
      rw [hk, pow_succ]
      ring

theorem bits_mul_two_pow_odd (h : Nat) :
    ∀ k j, ((2 * h + 1) * 2^k).testBit j =
      if j < k then false else if j = k then true
      else (2 * h + 1).testBit (j - k) := by
  intro k
  induction k with
  | zero =>
    intro j
    cases j with
    | zero => simp
    | succ j => simp
  | succ k ih =>
    intro j
    have heq : (2 * h + 1) * 2^(k + 1) = 2 * ((2 * h + 1) * 2^k) := by
      rw [pow_succ]; ring
    rw [heq]
    cases j with
    | zero =>
      simp [testBit_eq_decide]
    | succ j =>
      have hbit : (2 * ((2 * h + 1) * 2^k)).testBit (j + 1) =
          ((2 * h + 1) * 2^k).testBit j := by
        rw [Nat.testBit_add_one]
        congr 1
        omega
      rw [hbit, ih j]
      split_ifs with h1 h2 h3 h4 <;> simp_all <;> omega

theorem bits_pred_mul_two_pow_odd (h : Nat) :
    ∀ k j, ((2 * h + 1) * 2^k - 1).testBit j =
      if j < k then true else if j = k then false
      else (2 * h).testBit (j - k) := by
  intro k
  induction k with
  | zero =>
    intro j
    have heq : (2 * h + 1) * 2^0 - 1 = 2 * h := by simp
    rw [heq]
    cases j with
    | zero => simp [testBit_eq_decide]
    | succ j => simp
  | succ k ih =>
    intro j
    have hpos : 0 < (2 * h + 1) * 2^k := by positivity
    have heq : (2 * h + 1) * 2^(k + 1) - 1 =
        2 * ((2 * h + 1) * 2^k - 1) + 1 := by
      rw [pow_succ]
      have : (2 * h + 1) * (2^k * 2) = 2 * ((2 * h + 1) * 2^k) := by ring
      omega
    rw [heq]
    cases j with
    | zero => simp [testBit_eq_decide]
    | succ j =>
      have hbit : (2 * ((2 * h + 1) * 2^k - 1) + 1).testBit (j + 1) =
          ((2 * h + 1) * 2^k - 1).testBit j := by
        rw [Nat.testBit_add_one]
        congr 1
        omega
      rw [hbit, ih j]
      split_ifs with h1 h2 h3 h4 <;> simp_all <;> omega

theorem trailing_bits_eq {k h t j : Nat} (ht : t + 1 = (2 * h + 1) * 2^k)
    (hj : k < j) : t.testBit j = (t + 1).testBit j := by
  have ht' : t = (2 * h + 1) * 2^k - 1 := by omega
  have e0 : (2 * h + 1) * 2^k - 1 + 1 = (2 * h + 1) * 2^k := by
    have : 0 < (2 * h + 1) * 2^k := by positivity
    omega
  rw [ht', e0, bits_pred_mul_two_pow_odd, bits_mul_two_pow_odd]
  simp only [show ¬ j < k by omega, show ¬ j = k by omega, ↓reduceIte]
  obtain ⟨d, rfl⟩ : ∃ d, j = k + d + 1 := ⟨j - k - 1, by omega⟩
  have e1 : k + d + 1 - k = d + 1 := by omega
  rw [e1, Nat.testBit_add_one, Nat.testBit_add_one]
  congr 1 <;> omega

def lowerPos (k : Nat) : Nat :=
  if k = 0 then 2^96 else ratioPos (k - 1) (2^k - 1)

theorem lowerPos_gap {k : Nat} (hk : k ≤ 18) :
    lowerPos k + 2^32 < cPos k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem ratioPos_zero (s : Nat) : ratioPos s 0 = 2^96 := by
  induction s with
  | zero => simp [ratioPos]
  | succ s ih => simp [ratioPos, ih]

theorem ratioPos_trailing {k h t : Nat} (ht : t + 1 = (2 * h + 1) * 2^k) :
    ratioPos k t = lowerPos k ∧ ratioPos k (t + 1) = cPos k := by
  have ht' : t = (2 * h + 1) * 2^k - 1 := by omega
  cases k with
  | zero =>
    constructor
    · simp only [lowerPos, ↓reduceIte]
      simp [ratioPos, ht', bits_pred_mul_two_pow_odd]
    · simp [ratioPos, ht, bits_mul_two_pow_odd]
  | succ k =>
    constructor
    · have hbit : t.testBit (k + 1) = false := by
        rw [ht', bits_pred_mul_two_pow_odd]
        simp
      have hcong : ratioPos k t = ratioPos k (2^(k + 1) - 1) := by
        apply ratioPos_congr
        intro j hj
        have hjk : j < k + 1 := by omega
        rw [ht', bits_pred_mul_two_pow_odd]
        have h2 : (2^(k + 1) - 1) = (2 * 0 + 1) * 2^(k + 1) - 1 := by ring
        rw [h2, bits_pred_mul_two_pow_odd]
        simp [hjk]
      simp only [lowerPos, show ¬ (k + 1 = 0) by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      simp only [ratioPos, hbit, Bool.false_eq_true, ↓reduceIte]
      exact hcong
    · have hbit : (t + 1).testBit (k + 1) = true := by
        rw [ht, bits_mul_two_pow_odd]
        simp
      have hcong : ratioPos k (t + 1) = 2^96 := by
        have : ratioPos k (t + 1) = ratioPos k 0 := by
          apply ratioPos_congr
          intro j hj
          have hjk : j < k + 1 := by omega
          rw [ht, bits_mul_two_pow_odd]
          simp [hjk]
        rw [this, ratioPos_zero]
      simp only [ratioPos, hbit, ↓reduceIte, hcong]
      rw [Nat.mul_div_cancel_left _ (by positivity : 0 < 2^96)]

theorem ratioPos_gap_stages {k t g : Nat}
    (hbase : ratioPos k t + g ≤ ratioPos k (t + 1))
    (hbits : ∀ j, k < j → t.testBit j = (t + 1).testBit j) :
    ∀ s, k ≤ s → s ≤ 18 → ratioPos s t + g ≤ ratioPos s (t + 1) := by
  intro s
  induction s with
  | zero =>
    intro hk _
    have : k = 0 := by omega
    subst this
    exact hbase
  | succ s ih =>
    intro hk hs
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact hbase
    · have ih' := ih (by omega) (by omega)
      have hbit : t.testBit (s + 1) = (t + 1).testBit (s + 1) :=
        hbits (s + 1) (by omega)
      simp only [ratioPos, ← hbit]
      split
      · exact gap_preserve ih' (cPos_ge (by omega))
      · exact ih'

theorem ratioPos_succ_gap {t : Nat} (ht : t < 443636) :
    ∃ g, 2^32 < g ∧ ratioPos 18 t + g ≤ ratioPos 18 (t + 1) := by
  obtain ⟨k, h, hk⟩ := exists_trailing (show 0 < t + 1 by omega)
  have hk18 : k ≤ 18 := by
    by_contra hc
    have h1 : 2^19 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2^k ≤ t + 1 := by
      rw [hk]
      exact Nat.le_mul_of_pos_left _ (by omega)
    norm_num at h1
    omega
  obtain ⟨h1, h2⟩ := ratioPos_trailing hk
  refine ⟨cPos k - lowerPos k, by have := lowerPos_gap hk18; omega, ?_⟩
  apply ratioPos_gap_stages _ (fun j hj => trailing_bits_eq hk hj) 18 hk18 le_rfl
  rw [h1, h2]
  have := lowerPos_gap hk18
  omega

theorem pricePos_succ_strict {t : Nat} (ht : t < 443636) :
    pricePos t < pricePos (t + 1) := by
  obtain ⟨g, hg, hgap⟩ := ratioPos_succ_gap ht
  simp only [pricePos]
  omega

theorem ratioPos18_mono {n m : Nat} (h : n ≤ m) (hm : m ≤ 443636) :
    ratioPos 18 n ≤ ratioPos 18 m := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have ih' := ih (by omega)
    obtain ⟨g, hg, hgap⟩ := ratioPos_succ_gap (by omega : m < 443636)
    omega

theorem pricePos_strictMono {n m : Nat} (h : n < m) (hm : m ≤ 443636) :
    pricePos n < pricePos m := by
  obtain ⟨d, rfl⟩ : ∃ d, m = n + 1 + d := ⟨m - n - 1, by omega⟩
  induction d with
  | zero => simpa using pricePos_succ_strict (by omega : n < 443636)
  | succ d ih =>
    have ih' : pricePos n < pricePos (n + 1 + d) := ih (by omega) (show n + 1 + d ≤ 443636 by omega)
    have hstep := pricePos_succ_strict (by omega : n + 1 + d < 443636)
    have e : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
    rw [e]
    exact lt_trans ih' hstep

theorem ratioPos_le_max {s n : Nat} (hs : s ≤ 18) (hn : n ≤ 443636) :
    ratioPos s n ≤ ratioPos 18 443636 :=
  le_trans (ratioPos_mono_stage hs le_rfl) (ratioPos18_mono hn le_rfl)

theorem ratioPos18_max_lt : ratioPos 18 443636 < 2^128 := by decide

def lowerNeg (k : Nat) : Nat :=
  if k = 0 then 2^64 else ratioNeg (k - 1) (2^k - 1)

theorem ratioNeg_zero (s : Nat) : ratioNeg s 0 = 2^64 := by
  induction s with
  | zero => simp [ratioNeg]
  | succ s ih => simp [ratioNeg, ih]

theorem ratioNeg_trailing {k h a : Nat} (ha : a = (2 * h + 1) * 2^k) :
    ratioNeg k a = cNeg k ∧ ratioNeg k (a - 1) = lowerNeg k := by
  have ha' : a - 1 = (2 * h + 1) * 2^k - 1 := by rw [ha]
  cases k with
  | zero =>
    constructor
    · simp [ratioNeg, ha, bits_mul_two_pow_odd]
    · simp only [lowerNeg, ↓reduceIte]
      simp [ratioNeg, ha', bits_pred_mul_two_pow_odd]
  | succ k =>
    constructor
    · have hbit : a.testBit (k + 1) = true := by
        rw [ha, bits_mul_two_pow_odd]
        simp
      have hcong : ratioNeg k a = 2^64 := by
        have h0 : ratioNeg k a = ratioNeg k 0 := by
          apply ratioNeg_congr
          intro j hj
          have hjk : j < k + 1 := by omega
          rw [ha, bits_mul_two_pow_odd]
          simp [hjk]
        rw [h0, ratioNeg_zero]
      simp only [ratioNeg, hbit, ↓reduceIte, hcong]
      rw [Nat.mul_div_cancel_left _ (by positivity : 0 < 2^64)]
    · have hbit : (a - 1).testBit (k + 1) = false := by
        rw [ha', bits_pred_mul_two_pow_odd]
        simp
      have hcong : ratioNeg k (a - 1) = ratioNeg k (2^(k + 1) - 1) := by
        apply ratioNeg_congr
        intro j hj
        have hjk : j < k + 1 := by omega
        rw [ha', bits_pred_mul_two_pow_odd]
        have h2 : (2^(k + 1) - 1) = (2 * 0 + 1) * 2^(k + 1) - 1 := by ring
        rw [h2, bits_pred_mul_two_pow_odd]
        simp [hjk]
      simp only [lowerNeg, show ¬ (k + 1 = 0) by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      simp only [ratioNeg, hbit, Bool.false_eq_true, ↓reduceIte]
      exact hcong

theorem lowerNeg_rel_gap {k : Nat} (hk : k ≤ 18) :
    100004 * cNeg k ≤ 100000 * lowerNeg k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rel_preserve {x y d e : Nat}
    (hinv : 100004 * x ≤ 100000 * y + 100000 * e) (hd : d ≤ 2^64) :
    100004 * (x * d / 2^64) ≤ 100000 * (y * d / 2^64) + 100000 * (e + 1) := by
  apply Nat.le_of_mul_le_mul_left (c := 2^64) _ (by positivity)
  have h1 : 2^64 * (x * d / 2^64) ≤ x * d := Nat.mul_div_le _ _
  have h2 : y * d + 1 ≤ 2^64 * (y * d / 2^64 + 1) := by
    have hdm := Nat.div_add_mod (y * d) (2^64)
    have hmod := Nat.mod_lt (y * d) (by positivity : 0 < 2^64)
    nlinarith [hdm, hmod]
  have hinv_mul : 100004 * (x * d) ≤ 100000 * (y * d) + 100000 * (e * d) := by
    have hmul := Nat.mul_le_mul_right d hinv
    nlinarith [hmul]
  have hed : e * d ≤ e * 2^64 := Nat.mul_le_mul_left e hd
  nlinarith [h1, h2, hinv_mul, hed]

theorem ratioNeg_rel_stages {k a : Nat}
    (hbase : 100004 * ratioNeg k a ≤ 100000 * ratioNeg k (a - 1))
    (hbits : ∀ j, k < j → a.testBit j = (a - 1).testBit j) :
    ∀ s, k ≤ s → s ≤ 18 →
      100004 * ratioNeg s a ≤ 100000 * ratioNeg s (a - 1) + 100000 * (s - k) := by
  intro s
  induction s with
  | zero =>
    intro hk _
    have : k = 0 := by omega
    subst this
    simpa using hbase
  | succ s ih =>
    intro hk hs
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simpa using hbase
    · have ih' := ih (by omega) (by omega)
      have hbit : a.testBit (s + 1) = (a - 1).testBit (s + 1) :=
        hbits (s + 1) (by omega)
      have e : s + 1 - k = (s - k) + 1 := by omega
      rw [e]
      simp only [ratioNeg, ← hbit]
      split
      · exact rel_preserve ih' (cNeg_le (by omega))
      · omega

def rNeg : Nat → Nat
  | 0 => 1001 | 1 => 1001 | 2 => 1001 | 3 => 1001 | 4 => 1001
  | 5 => 1002 | 6 => 1004 | 7 => 1007 | 8 => 1013 | 9 => 1026
  | 10 => 1053 | 11 => 1108 | 12 => 1228 | 13 => 1507 | 14 => 2269
  | 15 => 5147 | 16 => 26487 | 17 => 701537 | 18 => 492152883
  | _ => 1000

def prodNeg : Nat → Nat → Nat
  | 0, a => if a.testBit 0 then rNeg 0 else 1
  | s + 1, a => prodNeg s a * (if a.testBit (s + 1) then rNeg (s + 1) else 1)

def cntNeg : Nat → Nat → Nat
  | 0, a => if a.testBit 0 then 1 else 0
  | s + 1, a => cntNeg s a + (if a.testBit (s + 1) then 1 else 0)

def prodMax : Nat → Nat
  | 0 => max (rNeg 0) 1000
  | s + 1 => prodMax s * max (rNeg (s + 1)) 1000

theorem rNeg_ge_1000 (k : Nat) : 1000 ≤ rNeg k := by
  unfold rNeg
  split <;> norm_num

theorem rNeg_mul_cNeg_ge {k : Nat} (hk : k ≤ 18) :
    1000 * 2^64 ≤ rNeg k * cNeg k := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cntNeg_le (s a : Nat) : cntNeg s a ≤ s + 1 := by
  induction s with
  | zero => simp [cntNeg]; split <;> omega
  | succ s ih =>
    simp only [cntNeg]
    split <;> omega

theorem prodNeg_mul_pow_le (s a : Nat) :
    prodNeg s a * 1000 ^ ((s + 1) - cntNeg s a) ≤ prodMax s := by
  induction s with
  | zero =>
    simp only [prodNeg, cntNeg, prodMax]
    split <;> simp
  | succ s ih =>
    by_cases hbit : a.testBit (s + 1) = true
    · have e1 : (s + 1 + 1) - cntNeg (s + 1) a = (s + 1) - cntNeg s a := by
        simp only [cntNeg, hbit, ↓reduceIte]
        have := cntNeg_le s a
        omega
      simp only [prodNeg, hbit, ↓reduceIte, prodMax]
      rw [e1]
      calc prodNeg s a * rNeg (s + 1) * 1000 ^ ((s + 1) - cntNeg s a)
          = (prodNeg s a * 1000 ^ ((s + 1) - cntNeg s a)) * rNeg (s + 1) := by
            ring
        _ ≤ prodMax s * max (rNeg (s + 1)) 1000 :=
            Nat.mul_le_mul ih (le_max_left _ _)
    · have hbit' : a.testBit (s + 1) = false := by
        cases hb : a.testBit (s + 1) with
        | false => rfl
        | true => exact absurd hb hbit
      have e1 : (s + 1 + 1) - cntNeg (s + 1) a =
          ((s + 1) - cntNeg s a) + 1 := by
        simp only [cntNeg, hbit', Bool.false_eq_true, ↓reduceIte, add_zero]
        have := cntNeg_le s a
        omega
      simp only [prodNeg, hbit', Bool.false_eq_true, ↓reduceIte, mul_one,
        prodMax]
      rw [e1, pow_succ]
      calc prodNeg s a * (1000 ^ ((s + 1) - cntNeg s a) * 1000)
          = (prodNeg s a * 1000 ^ ((s + 1) - cntNeg s a)) * 1000 := by ring
        _ ≤ prodMax s * max (rNeg (s + 1)) 1000 :=
            Nat.mul_le_mul ih (le_max_right _ _)

theorem ratioNeg_lower_invariant {s a : Nat} (hs : s ≤ 18) :
    2^64 * 1000 ^ (cntNeg s a) ≤ (ratioNeg s a + s) * prodNeg s a := by
  induction s with
  | zero =>
    simp only [prodNeg, cntNeg, ratioNeg]
    split
    · decide
    · simp
  | succ s ih =>
    have ih' := ih (by omega)
    by_cases hbit : a.testBit (s + 1) = true
    · have hr : 1000 * 2^64 ≤ rNeg (s + 1) * cNeg (s + 1) :=
        rNeg_mul_cNeg_ge (by omega)
      have hr1 : 1000 ≤ rNeg (s + 1) := rNeg_ge_1000 _
      have ecnt : cntNeg (s + 1) a = cntNeg s a + 1 := by
        simp [cntNeg, hbit]
      rw [ecnt, pow_succ]
      simp only [ratioNeg, prodNeg, hbit, ↓reduceIte]
      apply Nat.le_of_mul_le_mul_left (c := 2^64) _ (by positivity)
      have hdiv : ratioNeg s a * cNeg (s + 1) + 1 ≤
          2^64 * (ratioNeg s a * cNeg (s + 1) / 2^64 + 1) := by
        have hdm := Nat.div_add_mod (ratioNeg s a * cNeg (s + 1)) (2^64)
        have hmod := Nat.mod_lt (ratioNeg s a * cNeg (s + 1))
          (by positivity : 0 < 2^64)
        nlinarith [hdm, hmod]
      have hA : ratioNeg s a * prodNeg s a * (1000 * 2^64) ≤
          (ratioNeg s a * cNeg (s + 1)) * (prodNeg s a * rNeg (s + 1)) := by
        have hmul := Nat.mul_le_mul_left (ratioNeg s a * prodNeg s a) hr
        nlinarith [hmul]
      have hB : s * prodNeg s a * (1000 * 2^64) ≤
          s * 2^64 * (prodNeg s a * rNeg (s + 1)) := by
        have hmul := Nat.mul_le_mul_left (s * prodNeg s a * 2^64) hr1
        nlinarith [hmul]
      have hC : 2^64 * (2^64 * 1000 ^ cntNeg s a * 1000) ≤
          (ratioNeg s a + s) * prodNeg s a * (1000 * 2^64) := by
        have hmul := Nat.mul_le_mul_right (1000 * 2^64) ih'
        nlinarith [hmul]
      have hdivP := Nat.mul_le_mul_right (prodNeg s a * rNeg (s + 1)) hdiv
      have hpow : 1000 ^ (cntNeg s a + 1) = 1000 ^ cntNeg s a * 1000 :=
        pow_succ _ _
      nlinarith [hdiv, hA, hB, hC, hdivP, hpow]
    · have hbit' : a.testBit (s + 1) = false := by
        cases hb : a.testBit (s + 1) with
        | false => rfl
        | true => exact absurd hb hbit
      have ecnt : cntNeg (s + 1) a = cntNeg s a := by
        simp [cntNeg, hbit']
      rw [ecnt]
      simp only [ratioNeg, prodNeg, hbit', Bool.false_eq_true, ↓reduceIte,
        mul_one]
      have hmul := Nat.mul_le_mul_right (prodNeg s a)
        (show ratioNeg s a + s ≤ ratioNeg s a + (s + 1) by omega)
      omega

theorem ratioNeg_gt {a : Nat} (ha : a ≤ 443636) :
    450000 < ratioNeg 18 a := by
  have hinv := ratioNeg_lower_invariant (s := 18) (a := a) le_rfl
  have hprod := prodNeg_mul_pow_le 18 a
  have hcnt := cntNeg_le 18 a
  have hmul1 := Nat.mul_le_mul_right (1000 ^ (19 - cntNeg 18 a)) hinv
  have hmul2 := Nat.mul_le_mul_left (ratioNeg 18 a + 18) hprod
  have hpow : 1000 ^ cntNeg 18 a * 1000 ^ (19 - cntNeg 18 a) = 1000 ^ 19 := by
    rw [← pow_add]
    congr 1
    omega
  by_contra hc
  push Not at hc
  have hnum : (450018 : Nat) * prodMax 18 < 2^64 * 1000 ^ 19 := by decide
  nlinarith [hmul1, hmul2, hpow, hnum,
    Nat.mul_le_mul_right (prodMax 18)
      (show ratioNeg 18 a + 18 ≤ 450018 by omega)]

theorem priceNeg_succ_strict {a : Nat} (ha : 1 ≤ a) (ha2 : a ≤ 443636) :
    priceNeg a < priceNeg (a - 1) := by
  obtain ⟨k, h, hk⟩ := exists_trailing (show 0 < a by omega)
  have hk18 : k ≤ 18 := by
    by_contra hc
    have h1 : 2^19 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2^k ≤ a := by
      rw [hk]
      exact Nat.le_mul_of_pos_left _ (by omega)
    norm_num at h1
    omega
  obtain ⟨h1, h2⟩ := ratioNeg_trailing hk
  have hbase : 100004 * ratioNeg k a ≤ 100000 * ratioNeg k (a - 1) := by
    rw [h1, h2]
    exact lowerNeg_rel_gap hk18
  have hbits : ∀ j, k < j → a.testBit j = (a - 1).testBit j := by
    intro j hj
    have htb := trailing_bits_eq (t := a - 1) (k := k) (h := h)
      (by omega) hj
    have e : a - 1 + 1 = a := by omega
    rw [e] at htb
    exact htb.symm
  have hrel := ratioNeg_rel_stages hbase hbits 18 hk18 le_rfl
  have hgt := ratioNeg_gt ha2
  simp only [priceNeg]
  omega

theorem priceNeg_strictMono {a b : Nat} (h : b < a) (ha : a ≤ 443636) :
    priceNeg a < priceNeg b := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + 1 + d := ⟨a - b - 1, by omega⟩
  induction d with
  | zero =>
    have e : b + 1 - 1 = b := by omega
    have hstep := priceNeg_succ_strict (a := b + 1) (by omega) (by omega)
    rwa [e] at hstep
  | succ d ih =>
    have ih' : priceNeg (b + 1 + d) < priceNeg b := ih (by omega) (show b + 1 + d ≤ 443636 by omega)
    have hstep := priceNeg_succ_strict (a := b + 1 + (d + 1)) (by omega) (by omega)
    have e : b + 1 + (d + 1) - 1 = b + 1 + d := by omega
    rw [e] at hstep
    exact lt_trans hstep ih'

theorem pricePos_ge (n : Nat) : 2^64 ≤ pricePos n := by
  simp only [pricePos]
  have h := ratioPos_ge (s := 18) (n := n) le_rfl
  omega

theorem priceNeg_lt {a : Nat} (ha : 1 ≤ a) (ha2 : a ≤ 443636) :
    priceNeg a < 2^64 := by
  have h := priceNeg_strictMono (a := a) (b := 0) (by omega) ha2
  simp only [priceNeg, ratioNeg_zero] at h
  exact h

theorem i32_and_mask_ne_zero {tick mask : Std.I32} {k : Nat}
    (h0 : 0 ≤ tick.val) (hmask : mask.bv.toNat = 2^k) :
    ((tick &&& mask) != 0#i32) = tick.val.toNat.testBit k := by
  have htoNat : tick.bv.toNat = tick.val.toNat := by
    have hbv : tick.bv.toNat < 4294967296 := tick.bv.isLt
    have hval : tick.val = if 2 * tick.bv.toNat < 2^32
        then (tick.bv.toNat : Int) else (tick.bv.toNat : Int) - 2^32 := rfl
    split at hval <;> omega
  by_cases hb : tick.val.toNat.testBit k = true
  · have hne : (tick &&& mask).bv.toNat ≠ 0 := by
      simp [IScalar.bv_and, BitVec.toNat_and, htoNat, hmask,
        Nat.and_two_pow, hb]
    have hne2 : (tick &&& mask) ≠ 0#i32 := by
      intro hcon
      apply hne
      rw [hcon]
      rfl
    simp [hne2, hb]
  · have hb' : tick.val.toNat.testBit k = false := by
      cases h : tick.val.toNat.testBit k with
      | false => rfl
      | true => exact absurd h hb
    have heq : (tick &&& mask).bv.toNat = 0 := by
      simp [IScalar.bv_and, BitVec.toNat_and, htoNat, hmask,
        Nat.and_two_pow, hb']
    have heq2 : (tick &&& mask) = 0#i32 := by
      apply IScalar.eq_of_val_eq
      show (tick &&& mask).val = 0
      change (if 2 * (tick &&& mask).bv.toNat < 2^32
        then ((tick &&& mask).bv.toNat : Int)
        else ((tick &&& mask).bv.toNat : Int) - 2^32) = 0
      rw [heq]
      norm_num
    simp [heq2, hb']

set_option maxHeartbeats 10000000 in
theorem get_sqrt_price_positive_tick_spec {tick : Std.I32}
    (h0 : 0 ≤ tick.val) (hhi : tick.val ≤ 443636) :
    math.tick_math.get_sqrt_price_positive_tick tick
      ⦃ p => p.val = pricePos tick.val.toNat ⦄ := by
  set n := tick.val.toNat with hn_def
  have hn : n ≤ 443636 := by omega
  unfold math.tick_math.get_sqrt_price_positive_tick
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  have _sp_try_into_u128_spec := @try_into_u128_spec
  have _sp_shift_right_96_spec := @shift_right_96_spec
  have _sp_mul_shift_96_spec := @mul_shift_96_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
  have hbit0 : (i != 0#i32) = n.testBit 0 := by
    have hi : i = tick &&& 1#i32 := by
      apply IScalar.eq_of_val_eq
      exact i_post
    rw [hi]
    exact i32_and_mask_ne_zero h0 (by decide)
  refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 0 n) ?_ ?_
  · by_cases hb : n.testBit 0 = true
    · simp only [hbit0, hb, ↓reduceIte, WP.spec_ok]
      simp only [ratioPos, hb, ↓reduceIte]
      rfl
    · have hb' : n.testBit 0 = false := by
        cases h : n.testBit 0 with
        | false => rfl
        | true => exact absurd h hb
      simp only [hbit0, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
      rfl
  · intro ratio hratio
    have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_mul_u256_spec := @mul_u256_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    have _sp_shift_word_right_spec := @shift_word_right_spec
    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
    have _sp_rev_next_spec := @rev_next_spec
    have _sp_num_words_spec := @num_words_spec
    have _sp_try_into_u128_spec := @try_into_u128_spec
    have _sp_shift_right_96_spec := @shift_right_96_spec
    have _sp_mul_shift_96_spec := @mul_shift_96_spec
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
    have hbit1 : (i1 != 0#i32) = n.testBit 1 := by
      have hi : i1 = tick &&& 2#i32 := by
        apply IScalar.eq_of_val_eq
        exact i1_post
      rw [hi]
      exact i32_and_mask_ne_zero h0 (by decide)
    refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 1 n) ?_ ?_
    · by_cases hb : n.testBit 1 = true
      · simp only [hbit1, hb, ↓reduceIte]
        refine WP.spec_mono (mul_shift_96_spec ratio _ ?_) ?_
        · have hle : ratioPos 1 n ≤ ratioPos 18 443636 :=
            ratioPos_le_max (by norm_num) hn
          have hlt := ratioPos18_max_lt
          rw [hratio]
          have heq : ratioPos 1 n = ratioPos 0 n * cPos 1 / 2^96 := by
            rw [show ratioPos 1 n = if n.testBit 1 then ratioPos 0 n * cPos 1 / 2^96 else ratioPos 0 n from rfl, hb]
            simp
          exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
        · intro r hr
          rw [hr, hratio]
          have heq : ratioPos 1 n = ratioPos 0 n * cPos 1 / 2^96 := by
            rw [show ratioPos 1 n = if n.testBit 1 then ratioPos 0 n * cPos 1 / 2^96 else ratioPos 0 n from rfl, hb]
            simp
          exact heq.symm
      · have hb' : n.testBit 1 = false := by
          cases h : n.testBit 1 with
          | false => rfl
          | true => exact absurd h hb
        simp only [hbit1, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rw [hratio]
        simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
    · intro ratio1 hratio1
      have _sp_lo_u128_spec := @lo_u128_spec
      have _sp_hi_u128_spec := @hi_u128_spec
      have _sp_u64_max_spec := @u64_max_spec
      have _sp_lo_spec := @lo_spec
      have _sp_hi_spec := @hi_spec
      have _sp_hi_lo_spec := @hi_lo_spec
      have _sp_new_spec := @new_spec
      have _sp_mul_u256_spec := @mul_u256_spec
      have _sp_copy_spec := @copy_spec
      have _sp_update_word_items := @update_word_items
      have _sp_shift_word_right_spec := @shift_word_right_spec
      have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
      have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
      have _sp_rev_next_spec := @rev_next_spec
      have _sp_num_words_spec := @num_words_spec
      have _sp_try_into_u128_spec := @try_into_u128_spec
      have _sp_shift_right_96_spec := @shift_right_96_spec
      have _sp_mul_shift_96_spec := @mul_shift_96_spec
      step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
      have hbit2 : (i2 != 0#i32) = n.testBit 2 := by
        have hi : i2 = tick &&& 4#i32 := by
          apply IScalar.eq_of_val_eq
          exact i2_post
        rw [hi]
        exact i32_and_mask_ne_zero h0 (by decide)
      refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 2 n) ?_ ?_
      · by_cases hb : n.testBit 2 = true
        · simp only [hbit2, hb, ↓reduceIte]
          refine WP.spec_mono (mul_shift_96_spec ratio1 _ ?_) ?_
          · have hle : ratioPos 2 n ≤ ratioPos 18 443636 :=
              ratioPos_le_max (by norm_num) hn
            have hlt := ratioPos18_max_lt
            rw [hratio1]
            have heq : ratioPos 2 n = ratioPos 1 n * cPos 2 / 2^96 := by
              rw [show ratioPos 2 n = if n.testBit 2 then ratioPos 1 n * cPos 2 / 2^96 else ratioPos 1 n from rfl, hb]
              simp
            exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
          · intro r hr
            rw [hr, hratio1]
            have heq : ratioPos 2 n = ratioPos 1 n * cPos 2 / 2^96 := by
              rw [show ratioPos 2 n = if n.testBit 2 then ratioPos 1 n * cPos 2 / 2^96 else ratioPos 1 n from rfl, hb]
              simp
            exact heq.symm
        · have hb' : n.testBit 2 = false := by
            cases h : n.testBit 2 with
            | false => rfl
            | true => exact absurd h hb
          simp only [hbit2, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          rw [hratio1]
          simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
      · intro ratio2 hratio2
        have _sp_lo_u128_spec := @lo_u128_spec
        have _sp_hi_u128_spec := @hi_u128_spec
        have _sp_u64_max_spec := @u64_max_spec
        have _sp_lo_spec := @lo_spec
        have _sp_hi_spec := @hi_spec
        have _sp_hi_lo_spec := @hi_lo_spec
        have _sp_new_spec := @new_spec
        have _sp_mul_u256_spec := @mul_u256_spec
        have _sp_copy_spec := @copy_spec
        have _sp_update_word_items := @update_word_items
        have _sp_shift_word_right_spec := @shift_word_right_spec
        have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
        have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
        have _sp_rev_next_spec := @rev_next_spec
        have _sp_num_words_spec := @num_words_spec
        have _sp_try_into_u128_spec := @try_into_u128_spec
        have _sp_shift_right_96_spec := @shift_right_96_spec
        have _sp_mul_shift_96_spec := @mul_shift_96_spec
        step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
        have hbit3 : (i3 != 0#i32) = n.testBit 3 := by
          have hi : i3 = tick &&& 8#i32 := by
            apply IScalar.eq_of_val_eq
            exact i3_post
          rw [hi]
          exact i32_and_mask_ne_zero h0 (by decide)
        refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 3 n) ?_ ?_
        · by_cases hb : n.testBit 3 = true
          · simp only [hbit3, hb, ↓reduceIte]
            refine WP.spec_mono (mul_shift_96_spec ratio2 _ ?_) ?_
            · have hle : ratioPos 3 n ≤ ratioPos 18 443636 :=
                ratioPos_le_max (by norm_num) hn
              have hlt := ratioPos18_max_lt
              rw [hratio2]
              have heq : ratioPos 3 n = ratioPos 2 n * cPos 3 / 2^96 := by
                rw [show ratioPos 3 n = if n.testBit 3 then ratioPos 2 n * cPos 3 / 2^96 else ratioPos 2 n from rfl, hb]
                simp
              exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
            · intro r hr
              rw [hr, hratio2]
              have heq : ratioPos 3 n = ratioPos 2 n * cPos 3 / 2^96 := by
                rw [show ratioPos 3 n = if n.testBit 3 then ratioPos 2 n * cPos 3 / 2^96 else ratioPos 2 n from rfl, hb]
                simp
              exact heq.symm
          · have hb' : n.testBit 3 = false := by
              cases h : n.testBit 3 with
              | false => rfl
              | true => exact absurd h hb
            simp only [hbit3, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            rw [hratio2]
            simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
        · intro ratio3 hratio3
          have _sp_lo_u128_spec := @lo_u128_spec
          have _sp_hi_u128_spec := @hi_u128_spec
          have _sp_u64_max_spec := @u64_max_spec
          have _sp_lo_spec := @lo_spec
          have _sp_hi_spec := @hi_spec
          have _sp_hi_lo_spec := @hi_lo_spec
          have _sp_new_spec := @new_spec
          have _sp_mul_u256_spec := @mul_u256_spec
          have _sp_copy_spec := @copy_spec
          have _sp_update_word_items := @update_word_items
          have _sp_shift_word_right_spec := @shift_word_right_spec
          have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
          have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
          have _sp_rev_next_spec := @rev_next_spec
          have _sp_num_words_spec := @num_words_spec
          have _sp_try_into_u128_spec := @try_into_u128_spec
          have _sp_shift_right_96_spec := @shift_right_96_spec
          have _sp_mul_shift_96_spec := @mul_shift_96_spec
          step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
          have hbit4 : (i4 != 0#i32) = n.testBit 4 := by
            have hi : i4 = tick &&& 16#i32 := by
              apply IScalar.eq_of_val_eq
              exact i4_post
            rw [hi]
            exact i32_and_mask_ne_zero h0 (by decide)
          refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 4 n) ?_ ?_
          · by_cases hb : n.testBit 4 = true
            · simp only [hbit4, hb, ↓reduceIte]
              refine WP.spec_mono (mul_shift_96_spec ratio3 _ ?_) ?_
              · have hle : ratioPos 4 n ≤ ratioPos 18 443636 :=
                  ratioPos_le_max (by norm_num) hn
                have hlt := ratioPos18_max_lt
                rw [hratio3]
                have heq : ratioPos 4 n = ratioPos 3 n * cPos 4 / 2^96 := by
                  rw [show ratioPos 4 n = if n.testBit 4 then ratioPos 3 n * cPos 4 / 2^96 else ratioPos 3 n from rfl, hb]
                  simp
                exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
              · intro r hr
                rw [hr, hratio3]
                have heq : ratioPos 4 n = ratioPos 3 n * cPos 4 / 2^96 := by
                  rw [show ratioPos 4 n = if n.testBit 4 then ratioPos 3 n * cPos 4 / 2^96 else ratioPos 3 n from rfl, hb]
                  simp
                exact heq.symm
            · have hb' : n.testBit 4 = false := by
                cases h : n.testBit 4 with
                | false => rfl
                | true => exact absurd h hb
              simp only [hbit4, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              rw [hratio3]
              simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
          · intro ratio4 hratio4
            have _sp_lo_u128_spec := @lo_u128_spec
            have _sp_hi_u128_spec := @hi_u128_spec
            have _sp_u64_max_spec := @u64_max_spec
            have _sp_lo_spec := @lo_spec
            have _sp_hi_spec := @hi_spec
            have _sp_hi_lo_spec := @hi_lo_spec
            have _sp_new_spec := @new_spec
            have _sp_mul_u256_spec := @mul_u256_spec
            have _sp_copy_spec := @copy_spec
            have _sp_update_word_items := @update_word_items
            have _sp_shift_word_right_spec := @shift_word_right_spec
            have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
            have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
            have _sp_rev_next_spec := @rev_next_spec
            have _sp_num_words_spec := @num_words_spec
            have _sp_try_into_u128_spec := @try_into_u128_spec
            have _sp_shift_right_96_spec := @shift_right_96_spec
            have _sp_mul_shift_96_spec := @mul_shift_96_spec
            step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
            have hbit5 : (i5 != 0#i32) = n.testBit 5 := by
              have hi : i5 = tick &&& 32#i32 := by
                apply IScalar.eq_of_val_eq
                exact i5_post
              rw [hi]
              exact i32_and_mask_ne_zero h0 (by decide)
            refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 5 n) ?_ ?_
            · by_cases hb : n.testBit 5 = true
              · simp only [hbit5, hb, ↓reduceIte]
                refine WP.spec_mono (mul_shift_96_spec ratio4 _ ?_) ?_
                · have hle : ratioPos 5 n ≤ ratioPos 18 443636 :=
                    ratioPos_le_max (by norm_num) hn
                  have hlt := ratioPos18_max_lt
                  rw [hratio4]
                  have heq : ratioPos 5 n = ratioPos 4 n * cPos 5 / 2^96 := by
                    rw [show ratioPos 5 n = if n.testBit 5 then ratioPos 4 n * cPos 5 / 2^96 else ratioPos 4 n from rfl, hb]
                    simp
                  exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                · intro r hr
                  rw [hr, hratio4]
                  have heq : ratioPos 5 n = ratioPos 4 n * cPos 5 / 2^96 := by
                    rw [show ratioPos 5 n = if n.testBit 5 then ratioPos 4 n * cPos 5 / 2^96 else ratioPos 4 n from rfl, hb]
                    simp
                  exact heq.symm
              · have hb' : n.testBit 5 = false := by
                  cases h : n.testBit 5 with
                  | false => rfl
                  | true => exact absurd h hb
                simp only [hbit5, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                rw [hratio4]
                simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
            · intro ratio5 hratio5
              have _sp_lo_u128_spec := @lo_u128_spec
              have _sp_hi_u128_spec := @hi_u128_spec
              have _sp_u64_max_spec := @u64_max_spec
              have _sp_lo_spec := @lo_spec
              have _sp_hi_spec := @hi_spec
              have _sp_hi_lo_spec := @hi_lo_spec
              have _sp_new_spec := @new_spec
              have _sp_mul_u256_spec := @mul_u256_spec
              have _sp_copy_spec := @copy_spec
              have _sp_update_word_items := @update_word_items
              have _sp_shift_word_right_spec := @shift_word_right_spec
              have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
              have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
              have _sp_rev_next_spec := @rev_next_spec
              have _sp_num_words_spec := @num_words_spec
              have _sp_try_into_u128_spec := @try_into_u128_spec
              have _sp_shift_right_96_spec := @shift_right_96_spec
              have _sp_mul_shift_96_spec := @mul_shift_96_spec
              step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
              have hbit6 : (i6 != 0#i32) = n.testBit 6 := by
                have hi : i6 = tick &&& 64#i32 := by
                  apply IScalar.eq_of_val_eq
                  exact i6_post
                rw [hi]
                exact i32_and_mask_ne_zero h0 (by decide)
              refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 6 n) ?_ ?_
              · by_cases hb : n.testBit 6 = true
                · simp only [hbit6, hb, ↓reduceIte]
                  refine WP.spec_mono (mul_shift_96_spec ratio5 _ ?_) ?_
                  · have hle : ratioPos 6 n ≤ ratioPos 18 443636 :=
                      ratioPos_le_max (by norm_num) hn
                    have hlt := ratioPos18_max_lt
                    rw [hratio5]
                    have heq : ratioPos 6 n = ratioPos 5 n * cPos 6 / 2^96 := by
                      rw [show ratioPos 6 n = if n.testBit 6 then ratioPos 5 n * cPos 6 / 2^96 else ratioPos 5 n from rfl, hb]
                      simp
                    exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                  · intro r hr
                    rw [hr, hratio5]
                    have heq : ratioPos 6 n = ratioPos 5 n * cPos 6 / 2^96 := by
                      rw [show ratioPos 6 n = if n.testBit 6 then ratioPos 5 n * cPos 6 / 2^96 else ratioPos 5 n from rfl, hb]
                      simp
                    exact heq.symm
                · have hb' : n.testBit 6 = false := by
                    cases h : n.testBit 6 with
                    | false => rfl
                    | true => exact absurd h hb
                  simp only [hbit6, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                  rw [hratio5]
                  simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
              · intro ratio6 hratio6
                have _sp_lo_u128_spec := @lo_u128_spec
                have _sp_hi_u128_spec := @hi_u128_spec
                have _sp_u64_max_spec := @u64_max_spec
                have _sp_lo_spec := @lo_spec
                have _sp_hi_spec := @hi_spec
                have _sp_hi_lo_spec := @hi_lo_spec
                have _sp_new_spec := @new_spec
                have _sp_mul_u256_spec := @mul_u256_spec
                have _sp_copy_spec := @copy_spec
                have _sp_update_word_items := @update_word_items
                have _sp_shift_word_right_spec := @shift_word_right_spec
                have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                have _sp_rev_next_spec := @rev_next_spec
                have _sp_num_words_spec := @num_words_spec
                have _sp_try_into_u128_spec := @try_into_u128_spec
                have _sp_shift_right_96_spec := @shift_right_96_spec
                have _sp_mul_shift_96_spec := @mul_shift_96_spec
                step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                have hbit7 : (i7 != 0#i32) = n.testBit 7 := by
                  have hi : i7 = tick &&& 128#i32 := by
                    apply IScalar.eq_of_val_eq
                    exact i7_post
                  rw [hi]
                  exact i32_and_mask_ne_zero h0 (by decide)
                refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 7 n) ?_ ?_
                · by_cases hb : n.testBit 7 = true
                  · simp only [hbit7, hb, ↓reduceIte]
                    refine WP.spec_mono (mul_shift_96_spec ratio6 _ ?_) ?_
                    · have hle : ratioPos 7 n ≤ ratioPos 18 443636 :=
                        ratioPos_le_max (by norm_num) hn
                      have hlt := ratioPos18_max_lt
                      rw [hratio6]
                      have heq : ratioPos 7 n = ratioPos 6 n * cPos 7 / 2^96 := by
                        rw [show ratioPos 7 n = if n.testBit 7 then ratioPos 6 n * cPos 7 / 2^96 else ratioPos 6 n from rfl, hb]
                        simp
                      exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                    · intro r hr
                      rw [hr, hratio6]
                      have heq : ratioPos 7 n = ratioPos 6 n * cPos 7 / 2^96 := by
                        rw [show ratioPos 7 n = if n.testBit 7 then ratioPos 6 n * cPos 7 / 2^96 else ratioPos 6 n from rfl, hb]
                        simp
                      exact heq.symm
                  · have hb' : n.testBit 7 = false := by
                      cases h : n.testBit 7 with
                      | false => rfl
                      | true => exact absurd h hb
                    simp only [hbit7, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    rw [hratio6]
                    simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                · intro ratio7 hratio7
                  have _sp_lo_u128_spec := @lo_u128_spec
                  have _sp_hi_u128_spec := @hi_u128_spec
                  have _sp_u64_max_spec := @u64_max_spec
                  have _sp_lo_spec := @lo_spec
                  have _sp_hi_spec := @hi_spec
                  have _sp_hi_lo_spec := @hi_lo_spec
                  have _sp_new_spec := @new_spec
                  have _sp_mul_u256_spec := @mul_u256_spec
                  have _sp_copy_spec := @copy_spec
                  have _sp_update_word_items := @update_word_items
                  have _sp_shift_word_right_spec := @shift_word_right_spec
                  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                  have _sp_rev_next_spec := @rev_next_spec
                  have _sp_num_words_spec := @num_words_spec
                  have _sp_try_into_u128_spec := @try_into_u128_spec
                  have _sp_shift_right_96_spec := @shift_right_96_spec
                  have _sp_mul_shift_96_spec := @mul_shift_96_spec
                  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                  have hbit8 : (i8 != 0#i32) = n.testBit 8 := by
                    have hi : i8 = tick &&& 256#i32 := by
                      apply IScalar.eq_of_val_eq
                      exact i8_post
                    rw [hi]
                    exact i32_and_mask_ne_zero h0 (by decide)
                  refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 8 n) ?_ ?_
                  · by_cases hb : n.testBit 8 = true
                    · simp only [hbit8, hb, ↓reduceIte]
                      refine WP.spec_mono (mul_shift_96_spec ratio7 _ ?_) ?_
                      · have hle : ratioPos 8 n ≤ ratioPos 18 443636 :=
                          ratioPos_le_max (by norm_num) hn
                        have hlt := ratioPos18_max_lt
                        rw [hratio7]
                        have heq : ratioPos 8 n = ratioPos 7 n * cPos 8 / 2^96 := by
                          rw [show ratioPos 8 n = if n.testBit 8 then ratioPos 7 n * cPos 8 / 2^96 else ratioPos 7 n from rfl, hb]
                          simp
                        exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                      · intro r hr
                        rw [hr, hratio7]
                        have heq : ratioPos 8 n = ratioPos 7 n * cPos 8 / 2^96 := by
                          rw [show ratioPos 8 n = if n.testBit 8 then ratioPos 7 n * cPos 8 / 2^96 else ratioPos 7 n from rfl, hb]
                          simp
                        exact heq.symm
                    · have hb' : n.testBit 8 = false := by
                        cases h : n.testBit 8 with
                        | false => rfl
                        | true => exact absurd h hb
                      simp only [hbit8, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                      rw [hratio7]
                      simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                  · intro ratio8 hratio8
                    have _sp_lo_u128_spec := @lo_u128_spec
                    have _sp_hi_u128_spec := @hi_u128_spec
                    have _sp_u64_max_spec := @u64_max_spec
                    have _sp_lo_spec := @lo_spec
                    have _sp_hi_spec := @hi_spec
                    have _sp_hi_lo_spec := @hi_lo_spec
                    have _sp_new_spec := @new_spec
                    have _sp_mul_u256_spec := @mul_u256_spec
                    have _sp_copy_spec := @copy_spec
                    have _sp_update_word_items := @update_word_items
                    have _sp_shift_word_right_spec := @shift_word_right_spec
                    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                    have _sp_rev_next_spec := @rev_next_spec
                    have _sp_num_words_spec := @num_words_spec
                    have _sp_try_into_u128_spec := @try_into_u128_spec
                    have _sp_shift_right_96_spec := @shift_right_96_spec
                    have _sp_mul_shift_96_spec := @mul_shift_96_spec
                    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                    have hbit9 : (i9 != 0#i32) = n.testBit 9 := by
                      have hi : i9 = tick &&& 512#i32 := by
                        apply IScalar.eq_of_val_eq
                        exact i9_post
                      rw [hi]
                      exact i32_and_mask_ne_zero h0 (by decide)
                    refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 9 n) ?_ ?_
                    · by_cases hb : n.testBit 9 = true
                      · simp only [hbit9, hb, ↓reduceIte]
                        refine WP.spec_mono (mul_shift_96_spec ratio8 _ ?_) ?_
                        · have hle : ratioPos 9 n ≤ ratioPos 18 443636 :=
                            ratioPos_le_max (by norm_num) hn
                          have hlt := ratioPos18_max_lt
                          rw [hratio8]
                          have heq : ratioPos 9 n = ratioPos 8 n * cPos 9 / 2^96 := by
                            rw [show ratioPos 9 n = if n.testBit 9 then ratioPos 8 n * cPos 9 / 2^96 else ratioPos 8 n from rfl, hb]
                            simp
                          exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                        · intro r hr
                          rw [hr, hratio8]
                          have heq : ratioPos 9 n = ratioPos 8 n * cPos 9 / 2^96 := by
                            rw [show ratioPos 9 n = if n.testBit 9 then ratioPos 8 n * cPos 9 / 2^96 else ratioPos 8 n from rfl, hb]
                            simp
                          exact heq.symm
                      · have hb' : n.testBit 9 = false := by
                          cases h : n.testBit 9 with
                          | false => rfl
                          | true => exact absurd h hb
                        simp only [hbit9, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                        rw [hratio8]
                        simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                    · intro ratio9 hratio9
                      have _sp_lo_u128_spec := @lo_u128_spec
                      have _sp_hi_u128_spec := @hi_u128_spec
                      have _sp_u64_max_spec := @u64_max_spec
                      have _sp_lo_spec := @lo_spec
                      have _sp_hi_spec := @hi_spec
                      have _sp_hi_lo_spec := @hi_lo_spec
                      have _sp_new_spec := @new_spec
                      have _sp_mul_u256_spec := @mul_u256_spec
                      have _sp_copy_spec := @copy_spec
                      have _sp_update_word_items := @update_word_items
                      have _sp_shift_word_right_spec := @shift_word_right_spec
                      have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                      have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                      have _sp_rev_next_spec := @rev_next_spec
                      have _sp_num_words_spec := @num_words_spec
                      have _sp_try_into_u128_spec := @try_into_u128_spec
                      have _sp_shift_right_96_spec := @shift_right_96_spec
                      have _sp_mul_shift_96_spec := @mul_shift_96_spec
                      step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                      have hbit10 : (i10 != 0#i32) = n.testBit 10 := by
                        have hi : i10 = tick &&& 1024#i32 := by
                          apply IScalar.eq_of_val_eq
                          exact i10_post
                        rw [hi]
                        exact i32_and_mask_ne_zero h0 (by decide)
                      refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 10 n) ?_ ?_
                      · by_cases hb : n.testBit 10 = true
                        · simp only [hbit10, hb, ↓reduceIte]
                          refine WP.spec_mono (mul_shift_96_spec ratio9 _ ?_) ?_
                          · have hle : ratioPos 10 n ≤ ratioPos 18 443636 :=
                              ratioPos_le_max (by norm_num) hn
                            have hlt := ratioPos18_max_lt
                            rw [hratio9]
                            have heq : ratioPos 10 n = ratioPos 9 n * cPos 10 / 2^96 := by
                              rw [show ratioPos 10 n = if n.testBit 10 then ratioPos 9 n * cPos 10 / 2^96 else ratioPos 9 n from rfl, hb]
                              simp
                            exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                          · intro r hr
                            rw [hr, hratio9]
                            have heq : ratioPos 10 n = ratioPos 9 n * cPos 10 / 2^96 := by
                              rw [show ratioPos 10 n = if n.testBit 10 then ratioPos 9 n * cPos 10 / 2^96 else ratioPos 9 n from rfl, hb]
                              simp
                            exact heq.symm
                        · have hb' : n.testBit 10 = false := by
                            cases h : n.testBit 10 with
                            | false => rfl
                            | true => exact absurd h hb
                          simp only [hbit10, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                          rw [hratio9]
                          simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                      · intro ratio10 hratio10
                        have _sp_lo_u128_spec := @lo_u128_spec
                        have _sp_hi_u128_spec := @hi_u128_spec
                        have _sp_u64_max_spec := @u64_max_spec
                        have _sp_lo_spec := @lo_spec
                        have _sp_hi_spec := @hi_spec
                        have _sp_hi_lo_spec := @hi_lo_spec
                        have _sp_new_spec := @new_spec
                        have _sp_mul_u256_spec := @mul_u256_spec
                        have _sp_copy_spec := @copy_spec
                        have _sp_update_word_items := @update_word_items
                        have _sp_shift_word_right_spec := @shift_word_right_spec
                        have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                        have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                        have _sp_rev_next_spec := @rev_next_spec
                        have _sp_num_words_spec := @num_words_spec
                        have _sp_try_into_u128_spec := @try_into_u128_spec
                        have _sp_shift_right_96_spec := @shift_right_96_spec
                        have _sp_mul_shift_96_spec := @mul_shift_96_spec
                        step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                        have hbit11 : (i11 != 0#i32) = n.testBit 11 := by
                          have hi : i11 = tick &&& 2048#i32 := by
                            apply IScalar.eq_of_val_eq
                            exact i11_post
                          rw [hi]
                          exact i32_and_mask_ne_zero h0 (by decide)
                        refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 11 n) ?_ ?_
                        · by_cases hb : n.testBit 11 = true
                          · simp only [hbit11, hb, ↓reduceIte]
                            refine WP.spec_mono (mul_shift_96_spec ratio10 _ ?_) ?_
                            · have hle : ratioPos 11 n ≤ ratioPos 18 443636 :=
                                ratioPos_le_max (by norm_num) hn
                              have hlt := ratioPos18_max_lt
                              rw [hratio10]
                              have heq : ratioPos 11 n = ratioPos 10 n * cPos 11 / 2^96 := by
                                rw [show ratioPos 11 n = if n.testBit 11 then ratioPos 10 n * cPos 11 / 2^96 else ratioPos 10 n from rfl, hb]
                                simp
                              exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                            · intro r hr
                              rw [hr, hratio10]
                              have heq : ratioPos 11 n = ratioPos 10 n * cPos 11 / 2^96 := by
                                rw [show ratioPos 11 n = if n.testBit 11 then ratioPos 10 n * cPos 11 / 2^96 else ratioPos 10 n from rfl, hb]
                                simp
                              exact heq.symm
                          · have hb' : n.testBit 11 = false := by
                              cases h : n.testBit 11 with
                              | false => rfl
                              | true => exact absurd h hb
                            simp only [hbit11, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                            rw [hratio10]
                            simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                        · intro ratio11 hratio11
                          have _sp_lo_u128_spec := @lo_u128_spec
                          have _sp_hi_u128_spec := @hi_u128_spec
                          have _sp_u64_max_spec := @u64_max_spec
                          have _sp_lo_spec := @lo_spec
                          have _sp_hi_spec := @hi_spec
                          have _sp_hi_lo_spec := @hi_lo_spec
                          have _sp_new_spec := @new_spec
                          have _sp_mul_u256_spec := @mul_u256_spec
                          have _sp_copy_spec := @copy_spec
                          have _sp_update_word_items := @update_word_items
                          have _sp_shift_word_right_spec := @shift_word_right_spec
                          have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                          have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                          have _sp_rev_next_spec := @rev_next_spec
                          have _sp_num_words_spec := @num_words_spec
                          have _sp_try_into_u128_spec := @try_into_u128_spec
                          have _sp_shift_right_96_spec := @shift_right_96_spec
                          have _sp_mul_shift_96_spec := @mul_shift_96_spec
                          step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                          have hbit12 : (i12 != 0#i32) = n.testBit 12 := by
                            have hi : i12 = tick &&& 4096#i32 := by
                              apply IScalar.eq_of_val_eq
                              exact i12_post
                            rw [hi]
                            exact i32_and_mask_ne_zero h0 (by decide)
                          refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 12 n) ?_ ?_
                          · by_cases hb : n.testBit 12 = true
                            · simp only [hbit12, hb, ↓reduceIte]
                              refine WP.spec_mono (mul_shift_96_spec ratio11 _ ?_) ?_
                              · have hle : ratioPos 12 n ≤ ratioPos 18 443636 :=
                                  ratioPos_le_max (by norm_num) hn
                                have hlt := ratioPos18_max_lt
                                rw [hratio11]
                                have heq : ratioPos 12 n = ratioPos 11 n * cPos 12 / 2^96 := by
                                  rw [show ratioPos 12 n = if n.testBit 12 then ratioPos 11 n * cPos 12 / 2^96 else ratioPos 11 n from rfl, hb]
                                  simp
                                exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                              · intro r hr
                                rw [hr, hratio11]
                                have heq : ratioPos 12 n = ratioPos 11 n * cPos 12 / 2^96 := by
                                  rw [show ratioPos 12 n = if n.testBit 12 then ratioPos 11 n * cPos 12 / 2^96 else ratioPos 11 n from rfl, hb]
                                  simp
                                exact heq.symm
                            · have hb' : n.testBit 12 = false := by
                                cases h : n.testBit 12 with
                                | false => rfl
                                | true => exact absurd h hb
                              simp only [hbit12, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                              rw [hratio11]
                              simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                          · intro ratio12 hratio12
                            have _sp_lo_u128_spec := @lo_u128_spec
                            have _sp_hi_u128_spec := @hi_u128_spec
                            have _sp_u64_max_spec := @u64_max_spec
                            have _sp_lo_spec := @lo_spec
                            have _sp_hi_spec := @hi_spec
                            have _sp_hi_lo_spec := @hi_lo_spec
                            have _sp_new_spec := @new_spec
                            have _sp_mul_u256_spec := @mul_u256_spec
                            have _sp_copy_spec := @copy_spec
                            have _sp_update_word_items := @update_word_items
                            have _sp_shift_word_right_spec := @shift_word_right_spec
                            have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                            have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                            have _sp_rev_next_spec := @rev_next_spec
                            have _sp_num_words_spec := @num_words_spec
                            have _sp_try_into_u128_spec := @try_into_u128_spec
                            have _sp_shift_right_96_spec := @shift_right_96_spec
                            have _sp_mul_shift_96_spec := @mul_shift_96_spec
                            step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                            have hbit13 : (i13 != 0#i32) = n.testBit 13 := by
                              have hi : i13 = tick &&& 8192#i32 := by
                                apply IScalar.eq_of_val_eq
                                exact i13_post
                              rw [hi]
                              exact i32_and_mask_ne_zero h0 (by decide)
                            refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 13 n) ?_ ?_
                            · by_cases hb : n.testBit 13 = true
                              · simp only [hbit13, hb, ↓reduceIte]
                                refine WP.spec_mono (mul_shift_96_spec ratio12 _ ?_) ?_
                                · have hle : ratioPos 13 n ≤ ratioPos 18 443636 :=
                                    ratioPos_le_max (by norm_num) hn
                                  have hlt := ratioPos18_max_lt
                                  rw [hratio12]
                                  have heq : ratioPos 13 n = ratioPos 12 n * cPos 13 / 2^96 := by
                                    rw [show ratioPos 13 n = if n.testBit 13 then ratioPos 12 n * cPos 13 / 2^96 else ratioPos 12 n from rfl, hb]
                                    simp
                                  exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                · intro r hr
                                  rw [hr, hratio12]
                                  have heq : ratioPos 13 n = ratioPos 12 n * cPos 13 / 2^96 := by
                                    rw [show ratioPos 13 n = if n.testBit 13 then ratioPos 12 n * cPos 13 / 2^96 else ratioPos 12 n from rfl, hb]
                                    simp
                                  exact heq.symm
                              · have hb' : n.testBit 13 = false := by
                                  cases h : n.testBit 13 with
                                  | false => rfl
                                  | true => exact absurd h hb
                                simp only [hbit13, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                rw [hratio12]
                                simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                            · intro ratio13 hratio13
                              have _sp_lo_u128_spec := @lo_u128_spec
                              have _sp_hi_u128_spec := @hi_u128_spec
                              have _sp_u64_max_spec := @u64_max_spec
                              have _sp_lo_spec := @lo_spec
                              have _sp_hi_spec := @hi_spec
                              have _sp_hi_lo_spec := @hi_lo_spec
                              have _sp_new_spec := @new_spec
                              have _sp_mul_u256_spec := @mul_u256_spec
                              have _sp_copy_spec := @copy_spec
                              have _sp_update_word_items := @update_word_items
                              have _sp_shift_word_right_spec := @shift_word_right_spec
                              have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                              have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                              have _sp_rev_next_spec := @rev_next_spec
                              have _sp_num_words_spec := @num_words_spec
                              have _sp_try_into_u128_spec := @try_into_u128_spec
                              have _sp_shift_right_96_spec := @shift_right_96_spec
                              have _sp_mul_shift_96_spec := @mul_shift_96_spec
                              step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                              have hbit14 : (i14 != 0#i32) = n.testBit 14 := by
                                have hi : i14 = tick &&& 16384#i32 := by
                                  apply IScalar.eq_of_val_eq
                                  exact i14_post
                                rw [hi]
                                exact i32_and_mask_ne_zero h0 (by decide)
                              refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 14 n) ?_ ?_
                              · by_cases hb : n.testBit 14 = true
                                · simp only [hbit14, hb, ↓reduceIte]
                                  refine WP.spec_mono (mul_shift_96_spec ratio13 _ ?_) ?_
                                  · have hle : ratioPos 14 n ≤ ratioPos 18 443636 :=
                                      ratioPos_le_max (by norm_num) hn
                                    have hlt := ratioPos18_max_lt
                                    rw [hratio13]
                                    have heq : ratioPos 14 n = ratioPos 13 n * cPos 14 / 2^96 := by
                                      rw [show ratioPos 14 n = if n.testBit 14 then ratioPos 13 n * cPos 14 / 2^96 else ratioPos 13 n from rfl, hb]
                                      simp
                                    exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                  · intro r hr
                                    rw [hr, hratio13]
                                    have heq : ratioPos 14 n = ratioPos 13 n * cPos 14 / 2^96 := by
                                      rw [show ratioPos 14 n = if n.testBit 14 then ratioPos 13 n * cPos 14 / 2^96 else ratioPos 13 n from rfl, hb]
                                      simp
                                    exact heq.symm
                                · have hb' : n.testBit 14 = false := by
                                    cases h : n.testBit 14 with
                                    | false => rfl
                                    | true => exact absurd h hb
                                  simp only [hbit14, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                  rw [hratio13]
                                  simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                              · intro ratio14 hratio14
                                have _sp_lo_u128_spec := @lo_u128_spec
                                have _sp_hi_u128_spec := @hi_u128_spec
                                have _sp_u64_max_spec := @u64_max_spec
                                have _sp_lo_spec := @lo_spec
                                have _sp_hi_spec := @hi_spec
                                have _sp_hi_lo_spec := @hi_lo_spec
                                have _sp_new_spec := @new_spec
                                have _sp_mul_u256_spec := @mul_u256_spec
                                have _sp_copy_spec := @copy_spec
                                have _sp_update_word_items := @update_word_items
                                have _sp_shift_word_right_spec := @shift_word_right_spec
                                have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                have _sp_rev_next_spec := @rev_next_spec
                                have _sp_num_words_spec := @num_words_spec
                                have _sp_try_into_u128_spec := @try_into_u128_spec
                                have _sp_shift_right_96_spec := @shift_right_96_spec
                                have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                                have hbit15 : (i15 != 0#i32) = n.testBit 15 := by
                                  have hi : i15 = tick &&& 32768#i32 := by
                                    apply IScalar.eq_of_val_eq
                                    exact i15_post
                                  rw [hi]
                                  exact i32_and_mask_ne_zero h0 (by decide)
                                refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 15 n) ?_ ?_
                                · by_cases hb : n.testBit 15 = true
                                  · simp only [hbit15, hb, ↓reduceIte]
                                    refine WP.spec_mono (mul_shift_96_spec ratio14 _ ?_) ?_
                                    · have hle : ratioPos 15 n ≤ ratioPos 18 443636 :=
                                        ratioPos_le_max (by norm_num) hn
                                      have hlt := ratioPos18_max_lt
                                      rw [hratio14]
                                      have heq : ratioPos 15 n = ratioPos 14 n * cPos 15 / 2^96 := by
                                        rw [show ratioPos 15 n = if n.testBit 15 then ratioPos 14 n * cPos 15 / 2^96 else ratioPos 14 n from rfl, hb]
                                        simp
                                      exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                    · intro r hr
                                      rw [hr, hratio14]
                                      have heq : ratioPos 15 n = ratioPos 14 n * cPos 15 / 2^96 := by
                                        rw [show ratioPos 15 n = if n.testBit 15 then ratioPos 14 n * cPos 15 / 2^96 else ratioPos 14 n from rfl, hb]
                                        simp
                                      exact heq.symm
                                  · have hb' : n.testBit 15 = false := by
                                      cases h : n.testBit 15 with
                                      | false => rfl
                                      | true => exact absurd h hb
                                    simp only [hbit15, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                    rw [hratio14]
                                    simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                                · intro ratio15 hratio15
                                  have _sp_lo_u128_spec := @lo_u128_spec
                                  have _sp_hi_u128_spec := @hi_u128_spec
                                  have _sp_u64_max_spec := @u64_max_spec
                                  have _sp_lo_spec := @lo_spec
                                  have _sp_hi_spec := @hi_spec
                                  have _sp_hi_lo_spec := @hi_lo_spec
                                  have _sp_new_spec := @new_spec
                                  have _sp_mul_u256_spec := @mul_u256_spec
                                  have _sp_copy_spec := @copy_spec
                                  have _sp_update_word_items := @update_word_items
                                  have _sp_shift_word_right_spec := @shift_word_right_spec
                                  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                  have _sp_rev_next_spec := @rev_next_spec
                                  have _sp_num_words_spec := @num_words_spec
                                  have _sp_try_into_u128_spec := @try_into_u128_spec
                                  have _sp_shift_right_96_spec := @shift_right_96_spec
                                  have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                                  have hbit16 : (i16 != 0#i32) = n.testBit 16 := by
                                    have hi : i16 = tick &&& 65536#i32 := by
                                      apply IScalar.eq_of_val_eq
                                      exact i16_post
                                    rw [hi]
                                    exact i32_and_mask_ne_zero h0 (by decide)
                                  refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 16 n) ?_ ?_
                                  · by_cases hb : n.testBit 16 = true
                                    · simp only [hbit16, hb, ↓reduceIte]
                                      refine WP.spec_mono (mul_shift_96_spec ratio15 _ ?_) ?_
                                      · have hle : ratioPos 16 n ≤ ratioPos 18 443636 :=
                                          ratioPos_le_max (by norm_num) hn
                                        have hlt := ratioPos18_max_lt
                                        rw [hratio15]
                                        have heq : ratioPos 16 n = ratioPos 15 n * cPos 16 / 2^96 := by
                                          rw [show ratioPos 16 n = if n.testBit 16 then ratioPos 15 n * cPos 16 / 2^96 else ratioPos 15 n from rfl, hb]
                                          simp
                                        exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                      · intro r hr
                                        rw [hr, hratio15]
                                        have heq : ratioPos 16 n = ratioPos 15 n * cPos 16 / 2^96 := by
                                          rw [show ratioPos 16 n = if n.testBit 16 then ratioPos 15 n * cPos 16 / 2^96 else ratioPos 15 n from rfl, hb]
                                          simp
                                        exact heq.symm
                                    · have hb' : n.testBit 16 = false := by
                                        cases h : n.testBit 16 with
                                        | false => rfl
                                        | true => exact absurd h hb
                                      simp only [hbit16, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                      rw [hratio15]
                                      simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                                  · intro ratio16 hratio16
                                    have _sp_lo_u128_spec := @lo_u128_spec
                                    have _sp_hi_u128_spec := @hi_u128_spec
                                    have _sp_u64_max_spec := @u64_max_spec
                                    have _sp_lo_spec := @lo_spec
                                    have _sp_hi_spec := @hi_spec
                                    have _sp_hi_lo_spec := @hi_lo_spec
                                    have _sp_new_spec := @new_spec
                                    have _sp_mul_u256_spec := @mul_u256_spec
                                    have _sp_copy_spec := @copy_spec
                                    have _sp_update_word_items := @update_word_items
                                    have _sp_shift_word_right_spec := @shift_word_right_spec
                                    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                    have _sp_rev_next_spec := @rev_next_spec
                                    have _sp_num_words_spec := @num_words_spec
                                    have _sp_try_into_u128_spec := @try_into_u128_spec
                                    have _sp_shift_right_96_spec := @shift_right_96_spec
                                    have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                                    have hbit17 : (i17 != 0#i32) = n.testBit 17 := by
                                      have hi : i17 = tick &&& 131072#i32 := by
                                        apply IScalar.eq_of_val_eq
                                        exact i17_post
                                      rw [hi]
                                      exact i32_and_mask_ne_zero h0 (by decide)
                                    refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 17 n) ?_ ?_
                                    · by_cases hb : n.testBit 17 = true
                                      · simp only [hbit17, hb, ↓reduceIte]
                                        refine WP.spec_mono (mul_shift_96_spec ratio16 _ ?_) ?_
                                        · have hle : ratioPos 17 n ≤ ratioPos 18 443636 :=
                                            ratioPos_le_max (by norm_num) hn
                                          have hlt := ratioPos18_max_lt
                                          rw [hratio16]
                                          have heq : ratioPos 17 n = ratioPos 16 n * cPos 17 / 2^96 := by
                                            rw [show ratioPos 17 n = if n.testBit 17 then ratioPos 16 n * cPos 17 / 2^96 else ratioPos 16 n from rfl, hb]
                                            simp
                                          exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                        · intro r hr
                                          rw [hr, hratio16]
                                          have heq : ratioPos 17 n = ratioPos 16 n * cPos 17 / 2^96 := by
                                            rw [show ratioPos 17 n = if n.testBit 17 then ratioPos 16 n * cPos 17 / 2^96 else ratioPos 16 n from rfl, hb]
                                            simp
                                          exact heq.symm
                                      · have hb' : n.testBit 17 = false := by
                                          cases h : n.testBit 17 with
                                          | false => rfl
                                          | true => exact absurd h hb
                                        simp only [hbit17, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                        rw [hratio16]
                                        simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                                    · intro ratio17 hratio17
                                      have _sp_lo_u128_spec := @lo_u128_spec
                                      have _sp_hi_u128_spec := @hi_u128_spec
                                      have _sp_u64_max_spec := @u64_max_spec
                                      have _sp_lo_spec := @lo_spec
                                      have _sp_hi_spec := @hi_spec
                                      have _sp_hi_lo_spec := @hi_lo_spec
                                      have _sp_new_spec := @new_spec
                                      have _sp_mul_u256_spec := @mul_u256_spec
                                      have _sp_copy_spec := @copy_spec
                                      have _sp_update_word_items := @update_word_items
                                      have _sp_shift_word_right_spec := @shift_word_right_spec
                                      have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                      have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                      have _sp_rev_next_spec := @rev_next_spec
                                      have _sp_num_words_spec := @num_words_spec
                                      have _sp_try_into_u128_spec := @try_into_u128_spec
                                      have _sp_shift_right_96_spec := @shift_right_96_spec
                                      have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                      step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                                      have hbit18 : (i18 != 0#i32) = n.testBit 18 := by
                                        have hi : i18 = tick &&& 262144#i32 := by
                                          apply IScalar.eq_of_val_eq
                                          exact i18_post
                                        rw [hi]
                                        exact i32_and_mask_ne_zero h0 (by decide)
                                      refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioPos 18 n) ?_ ?_
                                      · by_cases hb : n.testBit 18 = true
                                        · simp only [hbit18, hb, ↓reduceIte]
                                          refine WP.spec_mono (mul_shift_96_spec ratio17 _ ?_) ?_
                                          · have hle : ratioPos 18 n ≤ ratioPos 18 443636 :=
                                              ratioPos_le_max (by norm_num) hn
                                            have hlt := ratioPos18_max_lt
                                            rw [hratio17]
                                            have heq : ratioPos 18 n = ratioPos 17 n * cPos 18 / 2^96 := by
                                              rw [show ratioPos 18 n = if n.testBit 18 then ratioPos 17 n * cPos 18 / 2^96 else ratioPos 17 n from rfl, hb]
                                              simp
                                            exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                          · intro r hr
                                            rw [hr, hratio17]
                                            have heq : ratioPos 18 n = ratioPos 17 n * cPos 18 / 2^96 := by
                                              rw [show ratioPos 18 n = if n.testBit 18 then ratioPos 17 n * cPos 18 / 2^96 else ratioPos 17 n from rfl, hb]
                                              simp
                                            exact heq.symm
                                        · have hb' : n.testBit 18 = false := by
                                            cases h : n.testBit 18 with
                                            | false => rfl
                                            | true => exact absurd h hb
                                          simp only [hbit18, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                          rw [hratio17]
                                          simp only [ratioPos, hb', Bool.false_eq_true, ↓reduceIte]
                                      · intro ratio18 hratio18
                                        have _sp_lo_u128_spec := @lo_u128_spec
                                        have _sp_hi_u128_spec := @hi_u128_spec
                                        have _sp_u64_max_spec := @u64_max_spec
                                        have _sp_lo_spec := @lo_spec
                                        have _sp_hi_spec := @hi_spec
                                        have _sp_hi_lo_spec := @hi_lo_spec
                                        have _sp_new_spec := @new_spec
                                        have _sp_mul_u256_spec := @mul_u256_spec
                                        have _sp_copy_spec := @copy_spec
                                        have _sp_update_word_items := @update_word_items
                                        have _sp_shift_word_right_spec := @shift_word_right_spec
                                        have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                        have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                        have _sp_rev_next_spec := @rev_next_spec
                                        have _sp_num_words_spec := @num_words_spec
                                        have _sp_try_into_u128_spec := @try_into_u128_spec
                                        have _sp_shift_right_96_spec := @shift_right_96_spec
                                        have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                        step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec
                                        simp_all [pricePos, Nat.shiftRight_eq_div_pow]

theorem i32_abs_spec {tick : Std.I32}
    (hlo : -443636 ≤ tick.val) (hneg : tick.val < 0) :
    core.num.I32.abs tick ⦃ x => x.val = -tick.val ⦄ := by
  have hnat : (tick.val.natAbs : Int) = -tick.val := by omega
  have hb : IScalar.check_bounds .I32 (tick.val.natAbs : Int) := by
    simp only [IScalar.check_bounds, hnat]
    norm_num
    omega
  unfold core.num.I32.abs IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hb]
  simp [hnat]


theorem cNeg_lt {k : Nat} (hk : 1 ≤ k) (hk18 : k ≤ 18) : cNeg k < 2^64 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
    k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
    k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> decide

theorem ratioNeg_stage_spec {ratio c : Std.U128} {k a : Nat}
    (hk : 1 ≤ k) (hk18 : k ≤ 18) (hb : a.testBit k = true)
    (hr : ratio.val = ratioNeg (k - 1) a) (hc : c.val = cNeg k) :
    (do let x ← ratio * c; x >>> 64#i32) ⦃ r => r.val = ratioNeg k a ⦄ := by
  have hbound : ratio.val * c.val < 2^128 := by
    rw [hr, hc]
    have hle : ratioNeg (k - 1) a ≤ 2^64 := ratioNeg_le (by omega)
    have hclt : cNeg k < 2^64 := cNeg_lt hk hk18
    nlinarith [hle, hclt]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hr
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  have _sp_try_into_u128_spec := @try_into_u128_spec
  have _sp_shift_right_96_spec := @shift_right_96_spec
  have _sp_mul_shift_96_spec := @mul_shift_96_spec
  have _sp_i32_abs_spec := @i32_abs_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec <;> simp_all [ratioNeg, hb, Nat.shiftRight_eq_div_pow]

set_option maxHeartbeats 10000000 in
theorem get_sqrt_price_negative_tick_spec {tick : Std.I32}
    (hlo : -443636 ≤ tick.val) (hneg : tick.val < 0) :
    math.tick_math.get_sqrt_price_negative_tick tick
      ⦃ p => p.val = priceNeg (-tick.val).toNat ⦄ := by
  set a := (-tick.val).toNat with ha_def
  have ha : a ≤ 443636 := by omega
  unfold math.tick_math.get_sqrt_price_negative_tick
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  have _sp_try_into_u128_spec := @try_into_u128_spec
  have _sp_shift_right_96_spec := @shift_right_96_spec
  have _sp_mul_shift_96_spec := @mul_shift_96_spec
  have _sp_i32_abs_spec := @i32_abs_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
  have _sp_lo_u128_spec := @lo_u128_spec
  have _sp_hi_u128_spec := @hi_u128_spec
  have _sp_u64_max_spec := @u64_max_spec
  have _sp_lo_spec := @lo_spec
  have _sp_hi_spec := @hi_spec
  have _sp_hi_lo_spec := @hi_lo_spec
  have _sp_new_spec := @new_spec
  have _sp_mul_u256_spec := @mul_u256_spec
  have _sp_copy_spec := @copy_spec
  have _sp_update_word_items := @update_word_items
  have _sp_shift_word_right_spec := @shift_word_right_spec
  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
  have _sp_rev_next_spec := @rev_next_spec
  have _sp_num_words_spec := @num_words_spec
  have _sp_try_into_u128_spec := @try_into_u128_spec
  have _sp_shift_right_96_spec := @shift_right_96_spec
  have _sp_mul_shift_96_spec := @mul_shift_96_spec
  have _sp_i32_abs_spec := @i32_abs_spec
  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
  have hbit0 : (i != 0#i32) = a.testBit 0 := by
    have hi : i = abs_tick &&& 1#i32 := by
      apply IScalar.eq_of_val_eq
      exact i_post
    rw [hi]
    have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 1#i32) (k := 0) (by omega) (by decide)
    rwa [abs_tick_post] at h
  refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 0 a) ?_ ?_
  · by_cases hb : a.testBit 0 = true
    · simp only [hbit0, hb, ↓reduceIte, WP.spec_ok]
      simp only [ratioNeg, hb, ↓reduceIte]
      rfl
    · have hb' : a.testBit 0 = false := by
        cases h : a.testBit 0 with
        | false => rfl
        | true => exact absurd h hb
      simp only [hbit0, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
      rfl
  · intro ratio hratio
    have _sp_lo_u128_spec := @lo_u128_spec
    have _sp_hi_u128_spec := @hi_u128_spec
    have _sp_u64_max_spec := @u64_max_spec
    have _sp_lo_spec := @lo_spec
    have _sp_hi_spec := @hi_spec
    have _sp_hi_lo_spec := @hi_lo_spec
    have _sp_new_spec := @new_spec
    have _sp_mul_u256_spec := @mul_u256_spec
    have _sp_copy_spec := @copy_spec
    have _sp_update_word_items := @update_word_items
    have _sp_shift_word_right_spec := @shift_word_right_spec
    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
    have _sp_rev_next_spec := @rev_next_spec
    have _sp_num_words_spec := @num_words_spec
    have _sp_try_into_u128_spec := @try_into_u128_spec
    have _sp_shift_right_96_spec := @shift_right_96_spec
    have _sp_mul_shift_96_spec := @mul_shift_96_spec
    have _sp_i32_abs_spec := @i32_abs_spec
    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
    have hbit1 : (i1 != 0#i32) = a.testBit 1 := by
      have hi : i1 = abs_tick &&& 2#i32 := by
        apply IScalar.eq_of_val_eq
        exact i1_post
      rw [hi]
      have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 2#i32) (k := 1) (by omega) (by decide)
      rwa [abs_tick_post] at h
    refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 1 a) ?_ ?_
    · by_cases hb : a.testBit 1 = true
      · simp only [hbit1, hb, ↓reduceIte]
        exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio rfl
      · have hb' : a.testBit 1 = false := by
          cases h : a.testBit 1 with
          | false => rfl
          | true => exact absurd h hb
        simp only [hbit1, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        rw [hratio]
        simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
    · intro ratio1 hratio1
      have _sp_lo_u128_spec := @lo_u128_spec
      have _sp_hi_u128_spec := @hi_u128_spec
      have _sp_u64_max_spec := @u64_max_spec
      have _sp_lo_spec := @lo_spec
      have _sp_hi_spec := @hi_spec
      have _sp_hi_lo_spec := @hi_lo_spec
      have _sp_new_spec := @new_spec
      have _sp_mul_u256_spec := @mul_u256_spec
      have _sp_copy_spec := @copy_spec
      have _sp_update_word_items := @update_word_items
      have _sp_shift_word_right_spec := @shift_word_right_spec
      have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
      have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
      have _sp_rev_next_spec := @rev_next_spec
      have _sp_num_words_spec := @num_words_spec
      have _sp_try_into_u128_spec := @try_into_u128_spec
      have _sp_shift_right_96_spec := @shift_right_96_spec
      have _sp_mul_shift_96_spec := @mul_shift_96_spec
      have _sp_i32_abs_spec := @i32_abs_spec
      step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
      have hbit2 : (i2 != 0#i32) = a.testBit 2 := by
        have hi : i2 = abs_tick &&& 4#i32 := by
          apply IScalar.eq_of_val_eq
          exact i2_post
        rw [hi]
        have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 4#i32) (k := 2) (by omega) (by decide)
        rwa [abs_tick_post] at h
      refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 2 a) ?_ ?_
      · by_cases hb : a.testBit 2 = true
        · simp only [hbit2, hb, ↓reduceIte]
          exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio1 rfl
        · have hb' : a.testBit 2 = false := by
            cases h : a.testBit 2 with
            | false => rfl
            | true => exact absurd h hb
          simp only [hbit2, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          rw [hratio1]
          simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
      · intro ratio2 hratio2
        have _sp_lo_u128_spec := @lo_u128_spec
        have _sp_hi_u128_spec := @hi_u128_spec
        have _sp_u64_max_spec := @u64_max_spec
        have _sp_lo_spec := @lo_spec
        have _sp_hi_spec := @hi_spec
        have _sp_hi_lo_spec := @hi_lo_spec
        have _sp_new_spec := @new_spec
        have _sp_mul_u256_spec := @mul_u256_spec
        have _sp_copy_spec := @copy_spec
        have _sp_update_word_items := @update_word_items
        have _sp_shift_word_right_spec := @shift_word_right_spec
        have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
        have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
        have _sp_rev_next_spec := @rev_next_spec
        have _sp_num_words_spec := @num_words_spec
        have _sp_try_into_u128_spec := @try_into_u128_spec
        have _sp_shift_right_96_spec := @shift_right_96_spec
        have _sp_mul_shift_96_spec := @mul_shift_96_spec
        have _sp_i32_abs_spec := @i32_abs_spec
        step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
        have hbit3 : (i3 != 0#i32) = a.testBit 3 := by
          have hi : i3 = abs_tick &&& 8#i32 := by
            apply IScalar.eq_of_val_eq
            exact i3_post
          rw [hi]
          have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 8#i32) (k := 3) (by omega) (by decide)
          rwa [abs_tick_post] at h
        refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 3 a) ?_ ?_
        · by_cases hb : a.testBit 3 = true
          · simp only [hbit3, hb, ↓reduceIte]
            exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio2 rfl
          · have hb' : a.testBit 3 = false := by
              cases h : a.testBit 3 with
              | false => rfl
              | true => exact absurd h hb
            simp only [hbit3, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
            rw [hratio2]
            simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
        · intro ratio3 hratio3
          have _sp_lo_u128_spec := @lo_u128_spec
          have _sp_hi_u128_spec := @hi_u128_spec
          have _sp_u64_max_spec := @u64_max_spec
          have _sp_lo_spec := @lo_spec
          have _sp_hi_spec := @hi_spec
          have _sp_hi_lo_spec := @hi_lo_spec
          have _sp_new_spec := @new_spec
          have _sp_mul_u256_spec := @mul_u256_spec
          have _sp_copy_spec := @copy_spec
          have _sp_update_word_items := @update_word_items
          have _sp_shift_word_right_spec := @shift_word_right_spec
          have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
          have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
          have _sp_rev_next_spec := @rev_next_spec
          have _sp_num_words_spec := @num_words_spec
          have _sp_try_into_u128_spec := @try_into_u128_spec
          have _sp_shift_right_96_spec := @shift_right_96_spec
          have _sp_mul_shift_96_spec := @mul_shift_96_spec
          have _sp_i32_abs_spec := @i32_abs_spec
          step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
          have hbit4 : (i4 != 0#i32) = a.testBit 4 := by
            have hi : i4 = abs_tick &&& 16#i32 := by
              apply IScalar.eq_of_val_eq
              exact i4_post
            rw [hi]
            have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 16#i32) (k := 4) (by omega) (by decide)
            rwa [abs_tick_post] at h
          refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 4 a) ?_ ?_
          · by_cases hb : a.testBit 4 = true
            · simp only [hbit4, hb, ↓reduceIte]
              exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio3 rfl
            · have hb' : a.testBit 4 = false := by
                cases h : a.testBit 4 with
                | false => rfl
                | true => exact absurd h hb
              simp only [hbit4, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
              rw [hratio3]
              simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
          · intro ratio4 hratio4
            have _sp_lo_u128_spec := @lo_u128_spec
            have _sp_hi_u128_spec := @hi_u128_spec
            have _sp_u64_max_spec := @u64_max_spec
            have _sp_lo_spec := @lo_spec
            have _sp_hi_spec := @hi_spec
            have _sp_hi_lo_spec := @hi_lo_spec
            have _sp_new_spec := @new_spec
            have _sp_mul_u256_spec := @mul_u256_spec
            have _sp_copy_spec := @copy_spec
            have _sp_update_word_items := @update_word_items
            have _sp_shift_word_right_spec := @shift_word_right_spec
            have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
            have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
            have _sp_rev_next_spec := @rev_next_spec
            have _sp_num_words_spec := @num_words_spec
            have _sp_try_into_u128_spec := @try_into_u128_spec
            have _sp_shift_right_96_spec := @shift_right_96_spec
            have _sp_mul_shift_96_spec := @mul_shift_96_spec
            have _sp_i32_abs_spec := @i32_abs_spec
            step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
            have hbit5 : (i5 != 0#i32) = a.testBit 5 := by
              have hi : i5 = abs_tick &&& 32#i32 := by
                apply IScalar.eq_of_val_eq
                exact i5_post
              rw [hi]
              have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 32#i32) (k := 5) (by omega) (by decide)
              rwa [abs_tick_post] at h
            refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 5 a) ?_ ?_
            · by_cases hb : a.testBit 5 = true
              · simp only [hbit5, hb, ↓reduceIte]
                exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio4 rfl
              · have hb' : a.testBit 5 = false := by
                  cases h : a.testBit 5 with
                  | false => rfl
                  | true => exact absurd h hb
                simp only [hbit5, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                rw [hratio4]
                simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
            · intro ratio5 hratio5
              have _sp_lo_u128_spec := @lo_u128_spec
              have _sp_hi_u128_spec := @hi_u128_spec
              have _sp_u64_max_spec := @u64_max_spec
              have _sp_lo_spec := @lo_spec
              have _sp_hi_spec := @hi_spec
              have _sp_hi_lo_spec := @hi_lo_spec
              have _sp_new_spec := @new_spec
              have _sp_mul_u256_spec := @mul_u256_spec
              have _sp_copy_spec := @copy_spec
              have _sp_update_word_items := @update_word_items
              have _sp_shift_word_right_spec := @shift_word_right_spec
              have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
              have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
              have _sp_rev_next_spec := @rev_next_spec
              have _sp_num_words_spec := @num_words_spec
              have _sp_try_into_u128_spec := @try_into_u128_spec
              have _sp_shift_right_96_spec := @shift_right_96_spec
              have _sp_mul_shift_96_spec := @mul_shift_96_spec
              have _sp_i32_abs_spec := @i32_abs_spec
              step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
              have hbit6 : (i6 != 0#i32) = a.testBit 6 := by
                have hi : i6 = abs_tick &&& 64#i32 := by
                  apply IScalar.eq_of_val_eq
                  exact i6_post
                rw [hi]
                have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 64#i32) (k := 6) (by omega) (by decide)
                rwa [abs_tick_post] at h
              refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 6 a) ?_ ?_
              · by_cases hb : a.testBit 6 = true
                · simp only [hbit6, hb, ↓reduceIte]
                  exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio5 rfl
                · have hb' : a.testBit 6 = false := by
                    cases h : a.testBit 6 with
                    | false => rfl
                    | true => exact absurd h hb
                  simp only [hbit6, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                  rw [hratio5]
                  simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
              · intro ratio6 hratio6
                have _sp_lo_u128_spec := @lo_u128_spec
                have _sp_hi_u128_spec := @hi_u128_spec
                have _sp_u64_max_spec := @u64_max_spec
                have _sp_lo_spec := @lo_spec
                have _sp_hi_spec := @hi_spec
                have _sp_hi_lo_spec := @hi_lo_spec
                have _sp_new_spec := @new_spec
                have _sp_mul_u256_spec := @mul_u256_spec
                have _sp_copy_spec := @copy_spec
                have _sp_update_word_items := @update_word_items
                have _sp_shift_word_right_spec := @shift_word_right_spec
                have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                have _sp_rev_next_spec := @rev_next_spec
                have _sp_num_words_spec := @num_words_spec
                have _sp_try_into_u128_spec := @try_into_u128_spec
                have _sp_shift_right_96_spec := @shift_right_96_spec
                have _sp_mul_shift_96_spec := @mul_shift_96_spec
                have _sp_i32_abs_spec := @i32_abs_spec
                step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                have hbit7 : (i7 != 0#i32) = a.testBit 7 := by
                  have hi : i7 = abs_tick &&& 128#i32 := by
                    apply IScalar.eq_of_val_eq
                    exact i7_post
                  rw [hi]
                  have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 128#i32) (k := 7) (by omega) (by decide)
                  rwa [abs_tick_post] at h
                refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 7 a) ?_ ?_
                · by_cases hb : a.testBit 7 = true
                  · simp only [hbit7, hb, ↓reduceIte]
                    exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio6 rfl
                  · have hb' : a.testBit 7 = false := by
                      cases h : a.testBit 7 with
                      | false => rfl
                      | true => exact absurd h hb
                    simp only [hbit7, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                    rw [hratio6]
                    simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                · intro ratio7 hratio7
                  have _sp_lo_u128_spec := @lo_u128_spec
                  have _sp_hi_u128_spec := @hi_u128_spec
                  have _sp_u64_max_spec := @u64_max_spec
                  have _sp_lo_spec := @lo_spec
                  have _sp_hi_spec := @hi_spec
                  have _sp_hi_lo_spec := @hi_lo_spec
                  have _sp_new_spec := @new_spec
                  have _sp_mul_u256_spec := @mul_u256_spec
                  have _sp_copy_spec := @copy_spec
                  have _sp_update_word_items := @update_word_items
                  have _sp_shift_word_right_spec := @shift_word_right_spec
                  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                  have _sp_rev_next_spec := @rev_next_spec
                  have _sp_num_words_spec := @num_words_spec
                  have _sp_try_into_u128_spec := @try_into_u128_spec
                  have _sp_shift_right_96_spec := @shift_right_96_spec
                  have _sp_mul_shift_96_spec := @mul_shift_96_spec
                  have _sp_i32_abs_spec := @i32_abs_spec
                  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                  have hbit8 : (i8 != 0#i32) = a.testBit 8 := by
                    have hi : i8 = abs_tick &&& 256#i32 := by
                      apply IScalar.eq_of_val_eq
                      exact i8_post
                    rw [hi]
                    have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 256#i32) (k := 8) (by omega) (by decide)
                    rwa [abs_tick_post] at h
                  refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 8 a) ?_ ?_
                  · by_cases hb : a.testBit 8 = true
                    · simp only [hbit8, hb, ↓reduceIte]
                      exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio7 rfl
                    · have hb' : a.testBit 8 = false := by
                        cases h : a.testBit 8 with
                        | false => rfl
                        | true => exact absurd h hb
                      simp only [hbit8, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                      rw [hratio7]
                      simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                  · intro ratio8 hratio8
                    have _sp_lo_u128_spec := @lo_u128_spec
                    have _sp_hi_u128_spec := @hi_u128_spec
                    have _sp_u64_max_spec := @u64_max_spec
                    have _sp_lo_spec := @lo_spec
                    have _sp_hi_spec := @hi_spec
                    have _sp_hi_lo_spec := @hi_lo_spec
                    have _sp_new_spec := @new_spec
                    have _sp_mul_u256_spec := @mul_u256_spec
                    have _sp_copy_spec := @copy_spec
                    have _sp_update_word_items := @update_word_items
                    have _sp_shift_word_right_spec := @shift_word_right_spec
                    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                    have _sp_rev_next_spec := @rev_next_spec
                    have _sp_num_words_spec := @num_words_spec
                    have _sp_try_into_u128_spec := @try_into_u128_spec
                    have _sp_shift_right_96_spec := @shift_right_96_spec
                    have _sp_mul_shift_96_spec := @mul_shift_96_spec
                    have _sp_i32_abs_spec := @i32_abs_spec
                    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                    have hbit9 : (i9 != 0#i32) = a.testBit 9 := by
                      have hi : i9 = abs_tick &&& 512#i32 := by
                        apply IScalar.eq_of_val_eq
                        exact i9_post
                      rw [hi]
                      have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 512#i32) (k := 9) (by omega) (by decide)
                      rwa [abs_tick_post] at h
                    refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 9 a) ?_ ?_
                    · by_cases hb : a.testBit 9 = true
                      · simp only [hbit9, hb, ↓reduceIte]
                        exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio8 rfl
                      · have hb' : a.testBit 9 = false := by
                          cases h : a.testBit 9 with
                          | false => rfl
                          | true => exact absurd h hb
                        simp only [hbit9, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                        rw [hratio8]
                        simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                    · intro ratio9 hratio9
                      have _sp_lo_u128_spec := @lo_u128_spec
                      have _sp_hi_u128_spec := @hi_u128_spec
                      have _sp_u64_max_spec := @u64_max_spec
                      have _sp_lo_spec := @lo_spec
                      have _sp_hi_spec := @hi_spec
                      have _sp_hi_lo_spec := @hi_lo_spec
                      have _sp_new_spec := @new_spec
                      have _sp_mul_u256_spec := @mul_u256_spec
                      have _sp_copy_spec := @copy_spec
                      have _sp_update_word_items := @update_word_items
                      have _sp_shift_word_right_spec := @shift_word_right_spec
                      have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                      have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                      have _sp_rev_next_spec := @rev_next_spec
                      have _sp_num_words_spec := @num_words_spec
                      have _sp_try_into_u128_spec := @try_into_u128_spec
                      have _sp_shift_right_96_spec := @shift_right_96_spec
                      have _sp_mul_shift_96_spec := @mul_shift_96_spec
                      have _sp_i32_abs_spec := @i32_abs_spec
                      step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                      have hbit10 : (i10 != 0#i32) = a.testBit 10 := by
                        have hi : i10 = abs_tick &&& 1024#i32 := by
                          apply IScalar.eq_of_val_eq
                          exact i10_post
                        rw [hi]
                        have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 1024#i32) (k := 10) (by omega) (by decide)
                        rwa [abs_tick_post] at h
                      refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 10 a) ?_ ?_
                      · by_cases hb : a.testBit 10 = true
                        · simp only [hbit10, hb, ↓reduceIte]
                          exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio9 rfl
                        · have hb' : a.testBit 10 = false := by
                            cases h : a.testBit 10 with
                            | false => rfl
                            | true => exact absurd h hb
                          simp only [hbit10, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                          rw [hratio9]
                          simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                      · intro ratio10 hratio10
                        have _sp_lo_u128_spec := @lo_u128_spec
                        have _sp_hi_u128_spec := @hi_u128_spec
                        have _sp_u64_max_spec := @u64_max_spec
                        have _sp_lo_spec := @lo_spec
                        have _sp_hi_spec := @hi_spec
                        have _sp_hi_lo_spec := @hi_lo_spec
                        have _sp_new_spec := @new_spec
                        have _sp_mul_u256_spec := @mul_u256_spec
                        have _sp_copy_spec := @copy_spec
                        have _sp_update_word_items := @update_word_items
                        have _sp_shift_word_right_spec := @shift_word_right_spec
                        have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                        have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                        have _sp_rev_next_spec := @rev_next_spec
                        have _sp_num_words_spec := @num_words_spec
                        have _sp_try_into_u128_spec := @try_into_u128_spec
                        have _sp_shift_right_96_spec := @shift_right_96_spec
                        have _sp_mul_shift_96_spec := @mul_shift_96_spec
                        have _sp_i32_abs_spec := @i32_abs_spec
                        step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                        have hbit11 : (i11 != 0#i32) = a.testBit 11 := by
                          have hi : i11 = abs_tick &&& 2048#i32 := by
                            apply IScalar.eq_of_val_eq
                            exact i11_post
                          rw [hi]
                          have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 2048#i32) (k := 11) (by omega) (by decide)
                          rwa [abs_tick_post] at h
                        refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 11 a) ?_ ?_
                        · by_cases hb : a.testBit 11 = true
                          · simp only [hbit11, hb, ↓reduceIte]
                            exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio10 rfl
                          · have hb' : a.testBit 11 = false := by
                              cases h : a.testBit 11 with
                              | false => rfl
                              | true => exact absurd h hb
                            simp only [hbit11, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                            rw [hratio10]
                            simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                        · intro ratio11 hratio11
                          have _sp_lo_u128_spec := @lo_u128_spec
                          have _sp_hi_u128_spec := @hi_u128_spec
                          have _sp_u64_max_spec := @u64_max_spec
                          have _sp_lo_spec := @lo_spec
                          have _sp_hi_spec := @hi_spec
                          have _sp_hi_lo_spec := @hi_lo_spec
                          have _sp_new_spec := @new_spec
                          have _sp_mul_u256_spec := @mul_u256_spec
                          have _sp_copy_spec := @copy_spec
                          have _sp_update_word_items := @update_word_items
                          have _sp_shift_word_right_spec := @shift_word_right_spec
                          have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                          have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                          have _sp_rev_next_spec := @rev_next_spec
                          have _sp_num_words_spec := @num_words_spec
                          have _sp_try_into_u128_spec := @try_into_u128_spec
                          have _sp_shift_right_96_spec := @shift_right_96_spec
                          have _sp_mul_shift_96_spec := @mul_shift_96_spec
                          have _sp_i32_abs_spec := @i32_abs_spec
                          step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                          have hbit12 : (i12 != 0#i32) = a.testBit 12 := by
                            have hi : i12 = abs_tick &&& 4096#i32 := by
                              apply IScalar.eq_of_val_eq
                              exact i12_post
                            rw [hi]
                            have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 4096#i32) (k := 12) (by omega) (by decide)
                            rwa [abs_tick_post] at h
                          refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 12 a) ?_ ?_
                          · by_cases hb : a.testBit 12 = true
                            · simp only [hbit12, hb, ↓reduceIte]
                              exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio11 rfl
                            · have hb' : a.testBit 12 = false := by
                                cases h : a.testBit 12 with
                                | false => rfl
                                | true => exact absurd h hb
                              simp only [hbit12, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                              rw [hratio11]
                              simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                          · intro ratio12 hratio12
                            have _sp_lo_u128_spec := @lo_u128_spec
                            have _sp_hi_u128_spec := @hi_u128_spec
                            have _sp_u64_max_spec := @u64_max_spec
                            have _sp_lo_spec := @lo_spec
                            have _sp_hi_spec := @hi_spec
                            have _sp_hi_lo_spec := @hi_lo_spec
                            have _sp_new_spec := @new_spec
                            have _sp_mul_u256_spec := @mul_u256_spec
                            have _sp_copy_spec := @copy_spec
                            have _sp_update_word_items := @update_word_items
                            have _sp_shift_word_right_spec := @shift_word_right_spec
                            have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                            have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                            have _sp_rev_next_spec := @rev_next_spec
                            have _sp_num_words_spec := @num_words_spec
                            have _sp_try_into_u128_spec := @try_into_u128_spec
                            have _sp_shift_right_96_spec := @shift_right_96_spec
                            have _sp_mul_shift_96_spec := @mul_shift_96_spec
                            have _sp_i32_abs_spec := @i32_abs_spec
                            step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                            have hbit13 : (i13 != 0#i32) = a.testBit 13 := by
                              have hi : i13 = abs_tick &&& 8192#i32 := by
                                apply IScalar.eq_of_val_eq
                                exact i13_post
                              rw [hi]
                              have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 8192#i32) (k := 13) (by omega) (by decide)
                              rwa [abs_tick_post] at h
                            refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 13 a) ?_ ?_
                            · by_cases hb : a.testBit 13 = true
                              · simp only [hbit13, hb, ↓reduceIte]
                                exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio12 rfl
                              · have hb' : a.testBit 13 = false := by
                                  cases h : a.testBit 13 with
                                  | false => rfl
                                  | true => exact absurd h hb
                                simp only [hbit13, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                rw [hratio12]
                                simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                            · intro ratio13 hratio13
                              have _sp_lo_u128_spec := @lo_u128_spec
                              have _sp_hi_u128_spec := @hi_u128_spec
                              have _sp_u64_max_spec := @u64_max_spec
                              have _sp_lo_spec := @lo_spec
                              have _sp_hi_spec := @hi_spec
                              have _sp_hi_lo_spec := @hi_lo_spec
                              have _sp_new_spec := @new_spec
                              have _sp_mul_u256_spec := @mul_u256_spec
                              have _sp_copy_spec := @copy_spec
                              have _sp_update_word_items := @update_word_items
                              have _sp_shift_word_right_spec := @shift_word_right_spec
                              have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                              have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                              have _sp_rev_next_spec := @rev_next_spec
                              have _sp_num_words_spec := @num_words_spec
                              have _sp_try_into_u128_spec := @try_into_u128_spec
                              have _sp_shift_right_96_spec := @shift_right_96_spec
                              have _sp_mul_shift_96_spec := @mul_shift_96_spec
                              have _sp_i32_abs_spec := @i32_abs_spec
                              step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                              have hbit14 : (i14 != 0#i32) = a.testBit 14 := by
                                have hi : i14 = abs_tick &&& 16384#i32 := by
                                  apply IScalar.eq_of_val_eq
                                  exact i14_post
                                rw [hi]
                                have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 16384#i32) (k := 14) (by omega) (by decide)
                                rwa [abs_tick_post] at h
                              refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 14 a) ?_ ?_
                              · by_cases hb : a.testBit 14 = true
                                · simp only [hbit14, hb, ↓reduceIte]
                                  exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio13 rfl
                                · have hb' : a.testBit 14 = false := by
                                    cases h : a.testBit 14 with
                                    | false => rfl
                                    | true => exact absurd h hb
                                  simp only [hbit14, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                  rw [hratio13]
                                  simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                              · intro ratio14 hratio14
                                have _sp_lo_u128_spec := @lo_u128_spec
                                have _sp_hi_u128_spec := @hi_u128_spec
                                have _sp_u64_max_spec := @u64_max_spec
                                have _sp_lo_spec := @lo_spec
                                have _sp_hi_spec := @hi_spec
                                have _sp_hi_lo_spec := @hi_lo_spec
                                have _sp_new_spec := @new_spec
                                have _sp_mul_u256_spec := @mul_u256_spec
                                have _sp_copy_spec := @copy_spec
                                have _sp_update_word_items := @update_word_items
                                have _sp_shift_word_right_spec := @shift_word_right_spec
                                have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                have _sp_rev_next_spec := @rev_next_spec
                                have _sp_num_words_spec := @num_words_spec
                                have _sp_try_into_u128_spec := @try_into_u128_spec
                                have _sp_shift_right_96_spec := @shift_right_96_spec
                                have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                have _sp_i32_abs_spec := @i32_abs_spec
                                step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                                have hbit15 : (i15 != 0#i32) = a.testBit 15 := by
                                  have hi : i15 = abs_tick &&& 32768#i32 := by
                                    apply IScalar.eq_of_val_eq
                                    exact i15_post
                                  rw [hi]
                                  have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 32768#i32) (k := 15) (by omega) (by decide)
                                  rwa [abs_tick_post] at h
                                refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 15 a) ?_ ?_
                                · by_cases hb : a.testBit 15 = true
                                  · simp only [hbit15, hb, ↓reduceIte]
                                    exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio14 rfl
                                  · have hb' : a.testBit 15 = false := by
                                      cases h : a.testBit 15 with
                                      | false => rfl
                                      | true => exact absurd h hb
                                    simp only [hbit15, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                    rw [hratio14]
                                    simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                                · intro ratio15 hratio15
                                  have _sp_lo_u128_spec := @lo_u128_spec
                                  have _sp_hi_u128_spec := @hi_u128_spec
                                  have _sp_u64_max_spec := @u64_max_spec
                                  have _sp_lo_spec := @lo_spec
                                  have _sp_hi_spec := @hi_spec
                                  have _sp_hi_lo_spec := @hi_lo_spec
                                  have _sp_new_spec := @new_spec
                                  have _sp_mul_u256_spec := @mul_u256_spec
                                  have _sp_copy_spec := @copy_spec
                                  have _sp_update_word_items := @update_word_items
                                  have _sp_shift_word_right_spec := @shift_word_right_spec
                                  have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                  have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                  have _sp_rev_next_spec := @rev_next_spec
                                  have _sp_num_words_spec := @num_words_spec
                                  have _sp_try_into_u128_spec := @try_into_u128_spec
                                  have _sp_shift_right_96_spec := @shift_right_96_spec
                                  have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                  have _sp_i32_abs_spec := @i32_abs_spec
                                  step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                                  have hbit16 : (i16 != 0#i32) = a.testBit 16 := by
                                    have hi : i16 = abs_tick &&& 65536#i32 := by
                                      apply IScalar.eq_of_val_eq
                                      exact i16_post
                                    rw [hi]
                                    have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 65536#i32) (k := 16) (by omega) (by decide)
                                    rwa [abs_tick_post] at h
                                  refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 16 a) ?_ ?_
                                  · by_cases hb : a.testBit 16 = true
                                    · simp only [hbit16, hb, ↓reduceIte]
                                      exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio15 rfl
                                    · have hb' : a.testBit 16 = false := by
                                        cases h : a.testBit 16 with
                                        | false => rfl
                                        | true => exact absurd h hb
                                      simp only [hbit16, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                      rw [hratio15]
                                      simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                                  · intro ratio16 hratio16
                                    have _sp_lo_u128_spec := @lo_u128_spec
                                    have _sp_hi_u128_spec := @hi_u128_spec
                                    have _sp_u64_max_spec := @u64_max_spec
                                    have _sp_lo_spec := @lo_spec
                                    have _sp_hi_spec := @hi_spec
                                    have _sp_hi_lo_spec := @hi_lo_spec
                                    have _sp_new_spec := @new_spec
                                    have _sp_mul_u256_spec := @mul_u256_spec
                                    have _sp_copy_spec := @copy_spec
                                    have _sp_update_word_items := @update_word_items
                                    have _sp_shift_word_right_spec := @shift_word_right_spec
                                    have _sp_shift_right_loop1_spec := @shift_right_loop1_spec
                                    have _sp_shift_right_loop0_spec := @shift_right_loop0_spec
                                    have _sp_rev_next_spec := @rev_next_spec
                                    have _sp_num_words_spec := @num_words_spec
                                    have _sp_try_into_u128_spec := @try_into_u128_spec
                                    have _sp_shift_right_96_spec := @shift_right_96_spec
                                    have _sp_mul_shift_96_spec := @mul_shift_96_spec
                                    have _sp_i32_abs_spec := @i32_abs_spec
                                    step* <;> try clear _sp_lo_u128_spec _sp_hi_u128_spec _sp_u64_max_spec _sp_lo_spec _sp_hi_spec _sp_hi_lo_spec _sp_new_spec _sp_mul_u256_spec _sp_copy_spec _sp_update_word_items _sp_shift_word_right_spec _sp_shift_right_loop1_spec _sp_shift_right_loop0_spec _sp_rev_next_spec _sp_num_words_spec _sp_try_into_u128_spec _sp_shift_right_96_spec _sp_mul_shift_96_spec _sp_i32_abs_spec
                                    have hbit17 : (i17 != 0#i32) = a.testBit 17 := by
                                      have hi : i17 = abs_tick &&& 131072#i32 := by
                                        apply IScalar.eq_of_val_eq
                                        exact i17_post
                                      rw [hi]
                                      have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 131072#i32) (k := 17) (by omega) (by decide)
                                      rwa [abs_tick_post] at h
                                    refine WP.spec_bind (Pₘ := fun r : Std.U128 => r.val = ratioNeg 17 a) ?_ ?_
                                    · by_cases hb : a.testBit 17 = true
                                      · simp only [hbit17, hb, ↓reduceIte]
                                        exact ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio16 rfl
                                      · have hb' : a.testBit 17 = false := by
                                          cases h : a.testBit 17 with
                                          | false => rfl
                                          | true => exact absurd h hb
                                        simp only [hbit17, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                        rw [hratio16]
                                        simp only [ratioNeg, hb', Bool.false_eq_true, ↓reduceIte]
                                    · intro ratio17 hratio17
                                      refine WP.spec_bind (Pₘ := fun i : Std.I32 => i = abs_tick &&& 262144#i32) ?_ ?_
                                      · simp [lift]
                                      · intro i18 hi18
                                        have hbit18 : (i18 != 0#i32) = a.testBit 18 := by
                                          rw [hi18]
                                          have h := i32_and_mask_ne_zero (tick := abs_tick) (mask := 262144#i32) (k := 18) (by omega) (by decide)
                                          rwa [abs_tick_post] at h
                                        by_cases hb : a.testBit 18 = true
                                        · simp only [hbit18, hb, ↓reduceIte]
                                          refine WP.spec_mono (ratioNeg_stage_spec (by norm_num) (by norm_num) hb hratio17 rfl) ?_
                                          intro r hr
                                          simp [priceNeg, hr]
                                        · have hb' : a.testBit 18 = false := by
                                            cases h : a.testBit 18 with
                                            | false => rfl
                                            | true => exact absurd h hb
                                          simp only [hbit18, hb', Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
                                          simp [priceNeg, hratio17, ratioNeg, hb']

theorem spec_to_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ x => p x ⦄) : ∃ v, m = Result.ok v ∧ p v := by
  cases m with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem sqrt_price_from_tick_index_spec {t : Std.I32}
    (hlo : -443636 ≤ t.val) (hhi : t.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index t
      ⦃ p => p.val = if 0 ≤ t.val then pricePos t.val.toNat
        else priceNeg (-t.val).toNat ⦄ := by
  by_cases ht : 0 ≤ t.val
  · simp only [ht, ↓reduceIte]
    unfold math.tick_math.sqrt_price_from_tick_index
    split_ifs with h
    · exact get_sqrt_price_positive_tick_spec ht hhi
    · exfalso
      scalar_tac
  · simp only [ht, ↓reduceIte]
    unfold math.tick_math.sqrt_price_from_tick_index
    split_ifs with h
    · exfalso
      scalar_tac
    · exact get_sqrt_price_negative_tick_spec hlo (by omega)

theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val) (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  obtain ⟨p, hp_eq, hp⟩ := spec_to_exists
    (sqrt_price_from_tick_index_spec (t := t) hlo (by omega))
  obtain ⟨p', hp'_eq, hp'⟩ := spec_to_exists
    (sqrt_price_from_tick_index_spec (t := t') (by omega) hhi)
  refine ⟨p, p', hp_eq, hp'_eq, ?_⟩
  by_cases ht : 0 ≤ t.val <;> by_cases ht' : 0 ≤ t'.val
  · simp only [ht, ht', ↓reduceIte] at hp hp'
    rw [hp, hp']
    exact pricePos_strictMono (by omega) (by omega)
  · omega
  · simp only [ht, ht', ↓reduceIte] at hp hp'
    rw [hp, hp']
    exact lt_of_lt_of_le
      (priceNeg_lt (a := (-t.val).toNat) (by omega) (by omega))
      (pricePos_ge _)
  · simp only [ht, ht', ↓reduceIte] at hp hp'
    rw [hp, hp']
    exact priceNeg_strictMono (by omega) (by omega)
