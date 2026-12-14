import OrcaWhirlpoolMath
section
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math.math.u256_math
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace B030
abbrev U := U256Muldiv
def mk (a b c d : Std.U64) : U := ⟨Array.make 4#usize [a,b,c,d]⟩
def v (x : U) : Nat := x.items.val.foldr (fun w acc => w.val + 2^64 * acc) 0

theorem bind_ok_inv {α β} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem v_mk (a b c d : Std.U64) :
    v (mk a b c d) = a.val + 2^64*b.val + 2^128*c.val + 2^192*d.val := by
  simp [v, mk]; ring

theorem exists_mk (x : U) : ∃ a b c d, x = mk a b c d := by
  have hlen : x.items.val.length = 4 := by have := x.items.property; simp at this ⊢
  match h : x.items.val with
  | [a,b,c,d] =>
    refine ⟨a,b,c,d, ?_⟩
    cases x; simp [mk, Array.eq_iff, h]
  | [] => simp [h] at hlen
  | [_] => simp [h] at hlen
  | [_,_] => simp [h] at hlen
  | [_,_,_] => simp [h] at hlen
  | _::_::_::_::_::_ => simp [h] at hlen

theorem copy_eq (x : U) : U256Muldiv.copy x = ok x := by
  obtain ⟨a,b,c,d,rfl⟩ := exists_mk x
  simp [U256Muldiv.copy, mk, Array.to_slice_mut, Array.to_slice, Array.from_slice,
    core.slice.Slice.copy_from_slice, Slice.len, lift, Array.repeat, Array.make]

theorem get0 (a b c d : Std.U64) : U256Muldiv.get_word (mk a b c d) 0#usize = ok a := by
  simp [U256Muldiv.get_word, mk, Array.index_usize]
theorem get1 (a b c d : Std.U64) : U256Muldiv.get_word (mk a b c d) 1#usize = ok b := by
  simp [U256Muldiv.get_word, mk, Array.index_usize]
theorem get2 (a b c d : Std.U64) : U256Muldiv.get_word (mk a b c d) 2#usize = ok c := by
  simp [U256Muldiv.get_word, mk, Array.index_usize]
theorem get3 (a b c d : Std.U64) : U256Muldiv.get_word (mk a b c d) 3#usize = ok d := by
  simp [U256Muldiv.get_word, mk, Array.index_usize]
theorem upd0 (a b c d e : Std.U64) : U256Muldiv.update_word (mk a b c d) 0#usize e = ok (mk e b c d) := by
  simp [U256Muldiv.update_word, mk, Array.update, Array.make]
theorem upd1 (a b c d e : Std.U64) : U256Muldiv.update_word (mk a b c d) 1#usize e = ok (mk a e c d) := by
  simp [U256Muldiv.update_word, mk, Array.update, Array.make]
theorem upd2 (a b c d e : Std.U64) : U256Muldiv.update_word (mk a b c d) 2#usize e = ok (mk a b e d) := by
  simp [U256Muldiv.update_word, mk, Array.update, Array.make]
theorem upd3 (a b c d e : Std.U64) : U256Muldiv.update_word (mk a b c d) 3#usize e = ok (mk a b c e) := by
  simp [U256Muldiv.update_word, mk, Array.update, Array.make]
theorem upd4_fail (a b c d e : Std.U64) : ∃ err, U256Muldiv.update_word (mk a b c d) 4#usize e = fail err := by
  simp [U256Muldiv.update_word, mk, Array.update]

-- iterator next equations, concrete
theorem rev_next (s e : Std.Usize) (h : s.val < e.val) :
    ∃ e' : Std.Usize, e'.val = e.val - 1 ∧
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨⟨s, e⟩⟩
      = ok (some e', ⟨⟨s, e'⟩⟩) := by
  refine ⟨UScalar.ofNatCore (e.val - 1) (by scalar_tac), by simp, ?_⟩
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.backward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h, show 1 ≤ e.val by omega]
theorem rev_next_none (s e : Std.Usize) (h : ¬ s.val < e.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨⟨s, e⟩⟩
      = ok (none, ⟨⟨s, e⟩⟩) := by
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.backward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h]
theorem fwd_next (s e : Std.Usize) (h : s.val < e.val) :
    ∃ s' : Std.Usize, s'.val = s.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ⟨s, e⟩
      = ok (some s, ⟨s', e⟩) := by
  have he := e.hBounds
  refine ⟨UScalar.ofNatCore (s.val + 1) (by scalar_tac), by simp, ?_⟩
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h,
    show s.val < UScalar.max UScalarTy.Usize by scalar_tac]
theorem fwd_next_none (s e : Std.Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ⟨s, e⟩
      = ok (none, ⟨s, e⟩) := by
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h]

theorem spec_ok_exists {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ z, m = ok z ∧ p z := by
  cases m with
  | ret z => exact ⟨z, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem u64_bound (x : Std.U64) : x.val < 2^64 := by
  have := x.hBounds; simpa using this
theorem u128_bound (x : Std.U128) : x.val < 2^128 := by
  have := x.hBounds; simpa using this
theorem u32_bound (x : Std.U32) : x.val < 2^32 := by
  have := x.hBounds; simpa using this

theorem add_ok {ty} {x y z : UScalar ty} (h : x + y = ok z) :
    z.val = x.val + y.val ∧ x.val + y.val < 2^ty.numBits := by
  have he := UScalar.add_equiv x y
  rw [h] at he; simp at he; exact ⟨he.2.1, he.1⟩
theorem sub_ok {ty} {x y z : UScalar ty} (h : x - y = ok z) :
    y.val ≤ x.val ∧ z.val = x.val - y.val := by
  have he := UScalar.sub_equiv x y
  rw [h] at he; simp at he; omega
theorem mul_ok {ty} {x y z : UScalar ty} (h : x * y = ok z) :
    z.val = x.val * y.val ∧ x.val * y.val ≤ UScalar.max ty := by
  have he := UScalar.mul_equiv x y
  have h' : UScalar.mul x y = ok z := h
  rw [h'] at he; simp at he; exact ⟨he.2.1, he.1⟩
theorem div_ok {ty} {x y z : UScalar ty} (h : x / y = ok z) :
    y.val ≠ 0 ∧ z.val = x.val / y.val := by
  by_cases hy : y.val = 0
  · exfalso
    have hybv : y.bv = 0 := by
      apply BitVec.eq_of_toNat_eq; simp only [UScalar.bv_toNat, hy]; rfl
    have : x / y = fail Error.divisionByZero := by
      simp [HDiv.hDiv, UScalar.div, hybv]
    rw [this] at h; simp at h
  · refine ⟨hy, ?_⟩
    obtain ⟨z', hz', hval, -⟩ := UScalar.div_bv_spec x hy
    rw [hz'] at h; have h2 := Result.ok_injective h; subst h2; exact hval
theorem rem_ok {ty} {x y z : UScalar ty} (h : x % y = ok z) :
    y.val ≠ 0 ∧ z.val = x.val % y.val := by
  by_cases hy : y.val = 0
  · exfalso
    have : x % y = fail Error.divisionByZero := by
      simp [HMod.hMod, UScalar.rem, hy]
    rw [this] at h; simp at h
  · refine ⟨hy, ?_⟩
    have hspec := UScalar.rem_bv_spec x hy
    rw [h] at hspec
    simp [WP.spec_ok] at hspec
    exact hspec.1

theorem shl_ok {ty} {x z : UScalar ty} {s : Std.U32} (h : x <<< s = ok z) :
    s.val < ty.numBits ∧ z.val = (x.val * 2^s.val) % 2^ty.numBits := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft] at h
  split at h
  · rename_i hs
    have h2 := Result.ok_injective h; subst h2
    refine ⟨hs, ?_⟩
    rw [show (⟨x.bv.shiftLeft s.val⟩ : UScalar ty).val = (x.bv.shiftLeft s.val).toNat from rfl]
    simp only [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft, ← UScalar.bv_toNat, Nat.shiftLeft_eq]
  · simp at h
theorem shr_ok {ty} {x z : UScalar ty} {s : Std.U32} (h : x >>> s = ok z) :
    s.val < ty.numBits ∧ z.val = x.val / 2^s.val := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar, UScalar.shiftRight] at h
  split at h
  · rename_i hs
    have h2 := Result.ok_injective h; subst h2
    refine ⟨hs, ?_⟩
    rw [show (⟨x.bv.ushiftRight s.val⟩ : UScalar ty).val = (x.bv.ushiftRight s.val).toNat from rfl]
    simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, ← UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]
  · simp at h

theorem cast_u64_u128 (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  simp [UScalar.cast_val_eq]; have := u64_bound x; omega
theorem cast_u128_u64 (x : Std.U128) : (UScalar.cast .U64 x).val = x.val % 2^64 := by
  simp [UScalar.cast_val_eq]
theorem cast_usize_u32 (x : Std.Usize) : (UScalar.cast .U32 x).val = x.val % 2^32 := by
  simp [UScalar.cast_val_eq]

-- lo / hi / hi_lo / new
theorem lo_eq (x : Std.U128) : ∃ w : Std.U64,
    orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x = ok w ∧
    w.val = x.val % 2^64 := by
  refine ⟨UScalar.cast .U64 (x &&& UScalar.cast .U128 core.num.U64.MAX), ?_, ?_⟩
  · simp [orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo, U64_MAX, lift]
  rw [cast_u128_u64]
  simp only [UScalar.val_and]
  have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
    rw [cast_u64_u128]; decide
  rw [hmax, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
theorem hi_eq (x : Std.U128) : ∃ w : Std.U64,
    orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x = ok w ∧
    w.val = x.val / 2^64 := by
  simp only [orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi]
  have hres0 : (U64_RESOLUTION).val = 64 := by simp [U64_RESOLUTION]
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.ShiftRight_spec x U64_RESOLUTION (by rw [hres0]; decide))
  refine ⟨UScalar.cast .U64 z, by simp [orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi, hz], ?_⟩
  rw [cast_u128_u64]
  have hb := u128_bound x
  have hz2 : z.val = x.val / 2^64 := by
    have := hzval.1
    rw [hres0, Nat.shiftRight_eq_div_pow] at this
    exact this
  rw [hz2]
  have : x.val / 2^64 < 2^64 := by omega
  omega
theorem hi_lo_eq (hi lo : Std.U64) : ∃ z : Std.U128,
    hi_lo hi lo = ok z ∧ z.val = hi.val * 2^64 + lo.val := by
  simp only [hi_lo]
  have hres0 : (U64_RESOLUTION).val = 64 := by simp [U64_RESOLUTION]
  obtain ⟨z1, hz1, hz1val0⟩ := spec_ok_exists (UScalar.ShiftLeft_spec (UScalar.cast .U128 hi) U64_RESOLUTION (UScalar.size .U128) (by rw [hres0]; decide) rfl)
  refine ⟨z1 ||| UScalar.cast .U128 lo, by simp [hi_lo, hz1, lift], ?_⟩
  have h1 : z1.val = (hi.val * 2^64) % 2^128 := by
    have := hz1val0.1
    rw [hres0, cast_u64_u128, Nat.shiftLeft_eq, show UScalar.size UScalarTy.U128 = 2^128 by scalar_tac] at this
    exact this
  have hb1 := u64_bound hi
  have hb2 := u64_bound lo
  have hz1val : z1.val = hi.val * 2^64 := by
    have hmod : (hi.val * 2^64) % 2^128 = hi.val * 2^64 := by
      apply Nat.mod_eq_of_lt; nlinarith [hb1]
    rw [h1, hmod]
  simp only [UScalar.val_or, cast_u64_u128, hz1val]
  have hor := Nat.shiftLeft_add_eq_or_of_lt (i := 64) hb2 hi.val
  rw [Nat.shiftLeft_eq] at hor
  omega
theorem new_eq (h l : Std.U128) : ∃ x : U,
    U256Muldiv.new h l = ok x ∧ v x = l.val + 2^128 * h.val := by
  obtain ⟨a, ha, hav⟩ := lo_eq l
  obtain ⟨b, hb, hbv⟩ := hi_eq l
  obtain ⟨c, hc, hcv⟩ := lo_eq h
  obtain ⟨d, hd, hdv⟩ := hi_eq h
  refine ⟨mk a b c d, ?_, ?_⟩
  · simp [U256Muldiv.new, ha, hb, hc, hd, mk]
  · rw [v_mk, hav, hbv, hcv, hdv]
    have hbl := u128_bound l
    have hbh := u128_bound h
    omega

-- generic loop ok-induction
theorem loop_ok {α β} (body : α → Result (ControlFlow α β)) (inv : α → Prop)
    (post : β → Prop) (measure : α → Nat)
    (hbody : ∀ x, inv x → ∀ r, body x = ok r →
      match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ x, inv x → ∀ y, Aeneas.Std.loop body x = ok y → post y := by
  have key : ∀ m x, measure x = m → inv x → ∀ y, Aeneas.Std.loop body x = ok y → post y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hinv y h
      unfold Aeneas.Std.loop at h
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      have hb := hbody x hinv r hr
      cases r with
      | done y' =>
        simp at h; subst h; exact hb
      | cont x' =>
        simp at h
        exact ih (measure x') (by rw [← hm]; exact hb.2) x' rfl hb.1 y h
  intro x hinv y h
  exact key (measure x) x rfl hinv y h


def w (x : U) (i : Nat) : Nat := (x.items.val[i]!).val
theorem w_bound (x : U) (i : Nat) : w x i < 2^64 := u64_bound _
theorem v_eq_w (x : U) : v x = w x 0 + 2^64 * w x 1 + 2^128 * w x 2 + 2^192 * w x 3 := by
  obtain ⟨a,b,c,d,rfl⟩ := exists_mk x
  simp [v, w, mk]; ring
theorem v_bound (x : U) : v x < 2^256 := by
  rw [v_eq_w]
  have h0 := w_bound x 0; have h1 := w_bound x 1
  have h2 := w_bound x 2; have h3 := w_bound x 3
  nlinarith [h0,h1,h2,h3]
theorem get_word_eq (x : U) (i : Std.Usize) (hi : i.val < 4) :
    ∃ z : Std.U64, U256Muldiv.get_word x i = ok z ∧ z.val = w x i.val := by
  have hlen : x.items.val.length = 4 := by have := x.items.property; simp at this ⊢
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec x.items i (by simp [hlen, hi]))
  refine ⟨z, hz, ?_⟩
  rw [hzval]
  simp [w, List.getElem!_eq_getElem?_getD, hlen, hi]
theorem get_word_u128_eq (x : U) (i : Std.Usize) (hi : i.val < 4) :
    ∃ z : Std.U128, U256Muldiv.get_word_u128 x i = ok z ∧ z.val = w x i.val := by
  obtain ⟨z, hz, hzval⟩ := get_word_eq x i hi
  refine ⟨UScalar.cast .U128 z, ?_, by rw [cast_u64_u128, hzval]⟩
  simp [U256Muldiv.get_word_u128, show x.items.index_usize i = ok z from hz]
theorem update_word_eq (x : U) (i : Std.Usize) (hi : i.val < 4) (e : Std.U64) :
    ∃ y : U, U256Muldiv.update_word x i e = ok y ∧
      (∀ j, j < 4 → w y j = if j = i.val then e.val else w x j) ∧
      v y + w x i.val * 2^(64*i.val) = v x + e.val * 2^(64*i.val) := by
  have hlen : x.items.val.length = 4 := by have := x.items.property; simp at this ⊢
  obtain ⟨arr, harr, harrval⟩ := spec_ok_exists (Array.update_spec x.items i e (by simp [hlen, hi]))
  refine ⟨⟨arr⟩, by simp [U256Muldiv.update_word, harr], ?_, ?_⟩
  · intro j hj
    have hval : arr.val = x.items.val.set i.val e := by rw [harrval]; simp
    simp only [w]
    rw [hval]
    by_cases hji : j = i.val
    · subst hji; simp [List.getElem!_eq_getElem?_getD, hlen, hi]
    · simp [List.getElem!_eq_getElem?_getD, hlen, hj, hji, List.getElem?_set_ne (Ne.symm hji)]
  · have hw : ∀ j, j < 4 → w ⟨arr⟩ j = if j = i.val then e.val else w x j := by
      intro j hj
      have hval : arr.val = x.items.val.set i.val e := by rw [harrval]; simp
      simp only [w]
      rw [hval]
      by_cases hji : j = i.val
      · subst hji; simp [List.getElem!_eq_getElem?_getD, hlen, hi]
      · simp [List.getElem!_eq_getElem?_getD, hlen, hj, hji, List.getElem?_set_ne (Ne.symm hji)]
    rw [v_eq_w ⟨arr⟩, v_eq_w x]
    have h0 := hw 0 (by omega); have h1 := hw 1 (by omega)
    have h2 := hw 2 (by omega); have h3 := hw 3 (by omega)
    have hicases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
    rcases hicases with h|h|h|h <;> rw [h0, h1, h2, h3] <;> simp [h] <;> ring

theorem loop_exists {α β} (body : α → Result (ControlFlow α β)) (inv : α → Prop)
    (post : β → Prop) (measure : α → Nat)
    (hbody : ∀ x, inv x → ∃ r, body x = ok r ∧
      match r with
      | .done y => post y
      | .cont x' => inv x' ∧ measure x' < measure x) :
    ∀ x, inv x → ∃ y, Aeneas.Std.loop body x = ok y ∧ post y := by
  have key : ∀ m x, measure x = m → inv x → ∃ y, Aeneas.Std.loop body x = ok y ∧ post y := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hinv
      obtain ⟨r, hr, hb⟩ := hbody x hinv
      unfold Aeneas.Std.loop
      rw [hr]
      cases r with
      | done y => exact ⟨y, by simp, hb⟩
      | cont x' =>
        simp only [bind_ok]
        exact ih (measure x') (by rw [← hm]; exact hb.2) x' rfl hb.1
  intro x hinv
  exact key (measure x) x rfl hinv

-- num_words
theorem num_words_spec (x : U) : ∃ k : Std.Usize, U256Muldiv.num_words x = ok k ∧
    k.val ≤ 4 ∧ (∀ i, k.val ≤ i → i < 4 → w x i = 0) ∧
    (k.val = 0 ∨ w x (k.val - 1) ≠ 0) := by
  have hloop : ∀ (it : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)),
      (∃ e : Std.Usize, it = ⟨⟨0#usize, e⟩⟩ ∧ e.val ≤ 4 ∧
        ∀ i, e.val ≤ i → i < 4 → w x i = 0) →
      ∃ k, U256Muldiv.num_words_loop it x.items = ok k ∧
        k.val ≤ 4 ∧ (∀ i, k.val ≤ i → i < 4 → w x i = 0) ∧
        (k.val = 0 ∨ w x (k.val - 1) ≠ 0) := by
    intro it hinv
    unfold U256Muldiv.num_words_loop
    apply loop_exists _ (fun it : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) => ∃ e : Std.Usize, it = ⟨⟨0#usize, e⟩⟩ ∧ e.val ≤ 4 ∧
        ∀ i, e.val ≤ i → i < 4 → w x i = 0)
      (fun k : Std.Usize => k.val ≤ 4 ∧ (∀ i, k.val ≤ i → i < 4 → w x i = 0) ∧
        (k.val = 0 ∨ w x (k.val - 1) ≠ 0)) (fun it => it.iter.end.val) _ it hinv
    rintro it ⟨e, rfl, he4, hzero⟩
    unfold U256Muldiv.num_words_loop.body
    by_cases he : e.val = 0
    · obtain ⟨e', he'val, hnext⟩ : ∃ e' : Std.Usize, e'.val = e.val ∧
          core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
            (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
            ⟨⟨0#usize, e⟩⟩ = ok (none, ⟨⟨0#usize, e⟩⟩) :=
        ⟨e, rfl, rev_next_none _ _ (by simp [he])⟩
      refine ⟨.done 0#usize, by simp [hnext], by simp, ?_, Or.inl rfl⟩
      intro i hi hi4
      exact hzero i (by simp at hi; omega) hi4
    · obtain ⟨e', he'val, hnext⟩ := rev_next 0#usize e (by simp; omega)
      obtain ⟨z, hz, hzval⟩ : ∃ z : Std.U64, Array.index_usize x.items e' = ok z ∧ z.val = w x e'.val := by
        have hlen : x.items.val.length = 4 := by have := x.items.property; simp at this ⊢
        obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec x.items e' (by simp [hlen]; omega))
        refine ⟨z, hz, ?_⟩
        rw [hzval]; simp [w, List.getElem!_eq_getElem?_getD, hlen, show e'.val < 4 by omega]
      by_cases hz0 : z.val = 0
      · refine ⟨.cont ⟨⟨0#usize, e'⟩⟩, by simp [hnext, hz, hz0], ⟨e', rfl, by omega, ?_⟩, by simp; omega⟩
        intro i hi hi4
        by_cases hie : i = e'.val
        · subst hie; rw [← hzval]; exact hz0
        · exact hzero i (by omega) hi4
      · obtain ⟨k, hk, hkval⟩ : ∃ k : Std.Usize, e' + 1#usize = ok k ∧ k.val = e'.val + 1 := by
          obtain ⟨k, hk, hkval⟩ := spec_ok_exists (UScalar.add_spec (x := e') (y := 1#usize) (by scalar_tac))
          exact ⟨k, hk, by simpa using hkval⟩
        refine ⟨.done k, by simp [hnext, hz, hz0, hk], by omega, ?_, Or.inr ?_⟩
        · intro i hi hi4
          exact hzero i (by omega) hi4
        · have : k.val - 1 = e'.val := by omega
          rw [this, ← hzval]; exact hz0
  obtain ⟨k, hk, hkpost⟩ := hloop ⟨⟨0#usize, 4#usize⟩⟩
    ⟨4#usize, rfl, by decide, by intro i hi hi4; simp at hi; omega⟩
  refine ⟨k, ?_, hkpost⟩
  have hlen : x.items.val.length = 4 := by have := x.items.property; simp at this ⊢
  simp [U256Muldiv.num_words, Array.to_slice, Slice.len, Slice.from_val, hlen,
    core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, lift]
  exact hk

theorem try_into_u128_spec (x : U) (h2 : w x 2 = 0) (h3 : w x 3 = 0) :
    ∃ z : Std.U128, U256Muldiv.try_into_u128 x = ok (core.result.Result.Ok z) ∧ z.val = v x := by
  obtain ⟨k, hk, hk4, hkzero, hkne⟩ := num_words_spec x
  have hk2 : k.val ≤ 2 := by
    by_contra h
    have h' : 2 < k.val := by omega
    have hcases : k.val = 3 ∨ k.val = 4 := by omega
    rcases hkne with hk0|hk0
    · omega
    · rcases hcases with hc|hc
      · rw [hc] at hk0; simp at hk0; exact hk0 h2
      · rw [hc] at hk0; simp at hk0; exact hk0 h3
  obtain ⟨a, b, c, d, rfl⟩ := exists_mk x
  have hc0 : c.val = 0 := by simpa [w, mk] using h2
  have hd0 : d.val = 0 := by simpa [w, mk] using h3
  obtain ⟨z1, hz1, hz1val⟩ : ∃ z : Std.U128, (UScalar.cast .U128 b) <<< U64_RESOLUTION = ok z ∧ z.val = b.val * 2^64 := by
    have hres0 : (U64_RESOLUTION).val = 64 := by simp [U64_RESOLUTION]
    obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.ShiftLeft_spec (UScalar.cast .U128 b) U64_RESOLUTION (UScalar.size .U128) (by rw [hres0]; decide) rfl)
    refine ⟨z, hz, ?_⟩
    have := hzval.1
    rw [hres0, cast_u64_u128, Nat.shiftLeft_eq, show UScalar.size UScalarTy.U128 = 2^128 by scalar_tac] at this
    rw [this]
    apply Nat.mod_eq_of_lt
    have := u64_bound b; nlinarith
  simp only [mk] at hk
  refine ⟨z1 ||| UScalar.cast .U128 a, ?_, ?_⟩
  · simp [U256Muldiv.try_into_u128, hk, show ¬ (2 < k.val) by omega, mk, Array.index_usize, hz1, lift]
  · simp only [UScalar.val_or, cast_u64_u128, hz1val]
    have hor := Nat.shiftLeft_add_eq_or_of_lt (i := 64) (u64_bound a) b.val
    rw [Nat.shiftLeft_eq] at hor
    rw [v_mk]
    have hc : c.val = 0 := hc0
    have hd : d.val = 0 := hd0
    omega


theorem add_ex {ty} (x y : UScalar ty) (hmax : UScalar.max ty = 2^ty.numBits - 1)
    (h : x.val + y.val < 2^ty.numBits) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.add_spec (x := x) (y := y) (by omega))
  exact ⟨z, hz, hzval⟩
theorem add_usize_ex (x y : Std.Usize) (h : x.val + y.val < 2^32) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.add_spec (x := x) (y := y) (by scalar_tac))
  exact ⟨z, hz, hzval⟩
theorem add_u32_ex (x y : Std.U32) (h : x.val + y.val < 2^32) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  add_ex x y (by scalar_tac) (by simpa using h)
theorem add_u64_ex (x y : Std.U64) (h : x.val + y.val < 2^64) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  add_ex x y (by scalar_tac) (by simpa using h)
theorem add_u128_ex (x y : Std.U128) (h : x.val + y.val < 2^128) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val :=
  add_ex x y (by scalar_tac) (by simpa using h)
theorem sub_ex {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzval.1⟩
theorem shl64_ex (x : Std.U64) (s : Std.U32) (h : s.val < 64) :
    ∃ z, x <<< s = ok z ∧ z.val = (x.val * 2^s.val) % 2^64 := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.ShiftLeft_spec x s (UScalar.size .U64) (by simpa using h) rfl)
  refine ⟨z, hz, ?_⟩
  rw [hzval.1, Nat.shiftLeft_eq, show UScalar.size UScalarTy.U64 = 2^64 by scalar_tac]
theorem shl128_ex (x : Std.U128) (s : Std.U32) (h : s.val < 128) :
    ∃ z, x <<< s = ok z ∧ z.val = (x.val * 2^s.val) % 2^128 := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.ShiftLeft_spec x s (UScalar.size .U128) (by simpa using h) rfl)
  refine ⟨z, hz, ?_⟩
  rw [hzval.1, Nat.shiftLeft_eq, show UScalar.size UScalarTy.U128 = 2^128 by scalar_tac]
theorem shr64_ex (x : Std.U64) (s : Std.U32) (h : s.val < 64) :
    ∃ z, x >>> s = ok z ∧ z.val = x.val / 2^s.val := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.ShiftRight_spec x s (by simpa using h))
  refine ⟨z, hz, ?_⟩
  rw [hzval.1, Nat.shiftRight_eq_div_pow]
theorem shr128_ex (x : Std.U128) (s : Std.U32) (h : s.val < 128) :
    ∃ z, x >>> s = ok z ∧ z.val = x.val / 2^s.val := by
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.ShiftRight_spec x s (by simpa using h))
  refine ⟨z, hz, ?_⟩
  rw [hzval.1, Nat.shiftRight_eq_div_pow]

theorem nat_word_shift (a s : Nat) (hs : s ≤ 64) :
    a * 2^s = (a * 2^s) % 2^64 + 2^64 * (a / 2^(64-s)) := by
  by_cases hs0 : s = 0
  · subst hs0; simp [Nat.div_add_mod]
    omega
  · have htu : 2^(64-s) * 2^s = 2^64 := by
      rw [← pow_add]; congr 1; omega
    have hdecomp : a = 2^(64-s) * (a / 2^(64-s)) + a % 2^(64-s) := by
      exact (Nat.div_add_mod a _).symm
    have hmod : (a * 2^s) % 2^64 = (a % 2^(64-s)) * 2^s := by
      have heq : a * 2^s = (a % 2^(64-s)) * 2^s + 2^64 * (a / 2^(64-s)) := by
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (a / 2^(64-s)) (2^s), ← Nat.mul_assoc, htu]; ring
      rw [heq, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hr : a % 2^(64-s) < 2^(64-s) := Nat.mod_lt _ (by positivity)
      nlinarith [hr, htu, show 0 < 2^s by positivity]
    have heq : a * 2^s = (a % 2^(64-s)) * 2^s + 2^64 * (a / 2^(64-s)) := by
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (a / 2^(64-s)) (2^s), ← Nat.mul_assoc, htu]; ring
    omega

theorem leading_zeros_spec (a : Std.U64) (ha : a.val ≠ 0) :
    (core.num.U64.leading_zeros a).val < 64 ∧
    2^63 ≤ a.val * 2^(core.num.U64.leading_zeros a).val ∧
    a.val * 2^(core.num.U64.leading_zeros a).val < 2^64 := by
  have hlog1 : 2^(Nat.log 2 a.val) ≤ a.val := Nat.pow_log_le_self 2 ha
  have hlog2 : a.val < 2^(Nat.log 2 a.val + 1) := Nat.lt_pow_succ_log_self (by omega) a.val
  have hloglt : Nat.log 2 a.val < 64 := by
    by_contra h
    push Not at h
    have : 2^64 ≤ 2^(Nat.log 2 a.val) := Nat.pow_le_pow_right (by omega) h
    have := u64_bound a
    omega
  have hbv : a.bv ≠ 0 := by
    intro h; apply ha; simp [← UScalar.bv_toNat, h]
  have hdef : (core.num.U64.leading_zeros a).val = 64 - Nat.log 2 a.val - 1 := by
    simp only [core.num.U64.leading_zeros, BitVec.leadingZeros, hbv, ↓reduceIte]
    rw [← UScalar.bv_toNat]
    simp [BitVec.toNat_ofNat]
    omega
  rw [hdef]
  set l := Nat.log 2 a.val with hl
  have hpow : 2^(64-l-1) * 2^l = 2^63 := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : 2^(64-l-1) * 2^(l+1) = 2^64 := by
    rw [← pow_add]; congr 1; omega
  refine ⟨by omega, ?_, ?_⟩
  · nlinarith [hlog1, hpow, show 0 < 2^(64-l-1) by positivity]
  · nlinarith [hlog2, hpow2, show 0 < 2^(64-l-1) by positivity]


theorem array_update_eq (x : U) (i : Std.Usize) (hi : i.val < 4) (e : Std.U64) :
    ∃ y : U, Array.update x.items i e = ok y.items ∧
      (∀ j, j < 4 → w y j = if j = i.val then e.val else w x j) := by
  obtain ⟨y, hy, hyw, -⟩ := update_word_eq x i hi e
  refine ⟨y, ?_, hyw⟩
  simp only [U256Muldiv.update_word] at hy
  obtain ⟨arr, harr, hy2⟩ := bind_ok_inv hy
  simp at hy2
  rw [← hy2]
  exact harr

theorem or_shift_left_word (x y s : Nat) (hs : 0 < s) (hs64 : s < 64) (hy : y < 2^64) :
    ((x * 2^s) % 2^64) ||| (y / 2^(64-s)) = (x * 2^s) % 2^64 + y / 2^(64-s) := by
  have hmod : (x * 2^s) % 2^64 = (x % 2^(64-s)) * 2^s := by
    have h := nat_word_shift x s (by omega)
    have h2 : (x % 2^(64-s)) * 2^s < 2^64 := by
      have hr : x % 2^(64-s) < 2^(64-s) := Nat.mod_lt _ (by positivity)
      have htu : 2^(64-s) * 2^s = 2^64 := by rw [← pow_add]; congr 1; omega
      nlinarith [hr, htu, show 0 < 2^s by positivity]
    have h3 : x * 2^s = (x % 2^(64-s)) * 2^s + 2^64 * (x / 2^(64-s)) := by
      have hdecomp : x = 2^(64-s) * (x / 2^(64-s)) + x % 2^(64-s) :=
        (Nat.div_add_mod x _).symm
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (x / 2^(64-s)) (2^s), ← Nat.mul_assoc,
        show 2^(64-s) * 2^s = 2^64 by rw [← pow_add]; congr 1; omega]
      ring
    omega
  rw [hmod]
  have hlt : y / 2^(64-s) < 2^s := by
    apply Nat.div_lt_of_lt_mul
    have htu : 2^(64-s) * 2^s = 2^64 := by rw [← pow_add]; congr 1; omega
    nlinarith [hy, htu]
  have hor := Nat.shiftLeft_add_eq_or_of_lt (i := s) hlt (x % 2^(64-s))
  rw [Nat.shiftLeft_eq] at hor
  omega
theorem or_shift_right_word (x y s : Nat) (hs : 0 < s) (hs64 : s < 64) (hx : x < 2^64) :
    (x / 2^s) ||| ((y * 2^(64-s)) % 2^64) = x / 2^s + (y * 2^(64-s)) % 2^64 := by
  have hmod : (y * 2^(64-s)) % 2^64 = (y % 2^s) * 2^(64-s) := by
    have h := nat_word_shift y (64-s) (by omega)
    rw [show 64 - (64-s) = s by omega] at h
    have h2 : (y % 2^s) * 2^(64-s) < 2^64 := by
      have hr : y % 2^s < 2^s := Nat.mod_lt _ (by positivity)
      have htu : 2^s * 2^(64-s) = 2^64 := by rw [← pow_add]; congr 1; omega
      nlinarith [hr, htu, show 0 < 2^(64-s) by positivity]
    have h3 : y * 2^(64-s) = (y % 2^s) * 2^(64-s) + 2^64 * (y / 2^s) := by
      have hdecomp : y = 2^s * (y / 2^s) + y % 2^s := (Nat.div_add_mod y _).symm
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (y / 2^s) (2^(64-s)), ← Nat.mul_assoc,
        show 2^s * 2^(64-s) = 2^64 by rw [← pow_add]; congr 1; omega]
      ring
    omega
  rw [hmod]
  have hlt : x / 2^s < 2^(64-s) := by
    apply Nat.div_lt_of_lt_mul
    have htu : 2^s * 2^(64-s) = 2^64 := by rw [← pow_add]; congr 1; omega
    nlinarith [hx, htu]
  have hor := Nat.shiftLeft_add_eq_or_of_lt (i := 64-s) hlt (y % 2^s)
  rw [Nat.shiftLeft_eq] at hor
  rw [Nat.or_comm, ← hor]; ring

theorem shift_left_spec (x : U) (s : Std.U32) (hs : s.val < 64) :
    ∃ y : U, U256Muldiv.shift_left x s = ok y ∧
      v y = (v x * 2^s.val) % 2^256 ∧
      ∀ j, j < 4 → w y j = (w x j * 2^s.val) % 2^64 +
        (if j = 0 then 0 else w x (j-1) / 2^(64-s.val)) := by
  by_cases hs0 : s.val = 0
  · refine ⟨x, ?_, ?_, ?_⟩
    · have hcond : ¬ s ≥ U64_RESOLUTION := by simp [U64_RESOLUTION]; omega
      have hloop0 : U256Muldiv.shift_left_loop0 s x = ok (s, x) := by
        unfold U256Muldiv.shift_left_loop0 Aeneas.Std.loop U256Muldiv.shift_left_loop0.body
        simp only [if_neg hcond]
        simp only [Aeneas.Std.bind_ok]
      have hcast : lift (UScalar.cast UScalarTy.U32 NUM_WORDS) = ok 4#u32 := by
        simp [NUM_WORDS, lift]
        ext
        simp [cast_usize_u32]
      obtain ⟨i1, hmul, hi1val⟩ : ∃ z : Std.U32, U64_RESOLUTION * 4#u32 = ok z ∧ z.val = 256 := by
        obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.mul_spec (x := U64_RESOLUTION) (y := 4#u32) (by simp [U64_RESOLUTION]; scalar_tac))
        exact ⟨z, hz, by simpa [U64_RESOLUTION] using hzval⟩
      have hge : ¬ s ≥ i1 := by simp [hi1val]; omega
      have hge2 : ¬ i1.val ≤ s.val := by simp [hi1val]; omega
      have hseq : s = 0#u32 := by
        exact UScalar.eq_of_val_eq (by simp [hs0])
      simp [U256Muldiv.shift_left, copy_eq, hloop0, hcast, hmul, hge, hge2, if_pos hseq,
        -U256Muldiv.shift_left_loop0.eq_1, -Aeneas.Std.loop.eq_1]
    · rw [hs0]; have h := v_bound x; simp; omega
    · intro j hj
      rw [hs0]
      have h := w_bound x j
      have h2 := w_bound x (j-1)
      split <;> simp <;> omega
  · have hspos : 0 < s.val := by omega
    -- loop1
    have hloop : ∀ (st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U),
        (∃ e : Std.Usize, st.1 = ⟨⟨1#usize, e⟩⟩ ∧ 1 ≤ e.val ∧ e.val ≤ 4 ∧
          (∀ j, e.val ≤ j → j < 4 → w st.2 j = (w x j * 2^s.val) % 2^64 + w x (j-1) / 2^(64-s.val)) ∧
          (∀ j, j < e.val → w st.2 j = w x j)) →
        ∃ y, U256Muldiv.shift_left_loop1 st.1 s st.2 = ok y ∧
          (∀ j, 1 ≤ j → j < 4 → w y j = (w x j * 2^s.val) % 2^64 + w x (j-1) / 2^(64-s.val)) ∧
          w y 0 = w x 0 := by
      intro st hinv
      unfold U256Muldiv.shift_left_loop1
      apply loop_exists _
        (fun st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U =>
          ∃ e : Std.Usize, st.1 = ⟨⟨1#usize, e⟩⟩ ∧ 1 ≤ e.val ∧ e.val ≤ 4 ∧
          (∀ j, e.val ≤ j → j < 4 → w st.2 j = (w x j * 2^s.val) % 2^64 + w x (j-1) / 2^(64-s.val)) ∧
          (∀ j, j < e.val → w st.2 j = w x j))
        (fun y : U => (∀ j, 1 ≤ j → j < 4 → w y j = (w x j * 2^s.val) % 2^64 + w x (j-1) / 2^(64-s.val)) ∧
          w y 0 = w x 0)
        (fun st => st.1.iter.end.val) _ st hinv
      rintro ⟨it, result⟩ ⟨e, rfl, he1, he4, hdone, hpend⟩
      unfold U256Muldiv.shift_left_loop1.body
      by_cases he : e.val = 1
      · refine ⟨.done result, by simp [rev_next_none 1#usize e (by simp [he])], ?_, hpend 0 (by omega)⟩
        intro j hj1 hj4
        exact hdone j (by omega) hj4
      · obtain ⟨i, hival, hnext⟩ := rev_next 1#usize e (by simp; omega)
        -- i = e-1 ≥ 1
        have hi1 : 1 ≤ i.val := by omega
        have hi4 : i.val < 4 := by omega
        obtain ⟨wi, hwi, hwival⟩ : ∃ z : Std.U64, Array.index_usize result.items i = ok z ∧ z.val = w x i.val := by
          have hlen : result.items.val.length = 4 := by have := result.items.property; simp at this ⊢
          obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec result.items i (by simp [hlen, hi4]))
          refine ⟨z, hz, ?_⟩
          rw [hzval]
          have : w result i.val = w x i.val := hpend i.val (by omega)
          simpa [w, hlen, hi4] using this
        obtain ⟨z1, hz1, hz1val⟩ := shl64_ex wi s hs
        obtain ⟨im1, him1, him1val⟩ := sub_ex i 1#usize (by simp; omega)
        obtain ⟨wim1, hwim1, hwim1val⟩ : ∃ z : Std.U64, Array.index_usize result.items im1 = ok z ∧ z.val = w x (i.val - 1) := by
          have hlen : result.items.val.length = 4 := by have := result.items.property; simp at this ⊢
          obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec result.items im1 (by simp [hlen]; omega))
          refine ⟨z, hz, ?_⟩
          have him1v : im1.val = i.val - 1 := by simpa using him1val
          simp only [hzval, him1v]
          have hw : w result (i.val - 1) = w x (i.val - 1) := hpend _ (by omega)
          unfold w at hw
          rw [List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (show i.val - 1 < result.items.val.length by
              rw [hlen]; omega)] at hw
          simpa [w] using hw
        obtain ⟨s', hs', hs'val⟩ := sub_ex U64_RESOLUTION s (by simp [U64_RESOLUTION]; omega)
        obtain ⟨z2, hz2, hz2val⟩ := shr64_ex wim1 s' (by
          have : s'.val = 64 - s.val := by simpa [U64_RESOLUTION] using hs'val
          omega)
        obtain ⟨y, hy, hyw⟩ := array_update_eq result i hi4 (z1 ||| z2)
        refine ⟨.cont (⟨⟨1#usize, i⟩⟩, y), by
          simp [hnext, hwi, hz1, him1, hwim1, hs', hz2, hy, lift], ⟨i, rfl, hi1, by omega, ?_, ?_⟩, by simp; omega⟩
        · intro j hj hj4
          rw [hyw j hj4]
          by_cases hji : j = i.val
          · subst hji
            simp only [if_pos rfl]
            simp only [UScalar.val_or, hz1val, hz2val, hwival, hwim1val]
            have hs'v : s'.val = 64 - s.val := by simpa [U64_RESOLUTION] using hs'val
            rw [hs'v]
            exact or_shift_left_word _ _ _ hspos hs (w_bound x _)
          · simp only [if_neg hji]
            exact hdone j (by omega) hj4
        · intro j hj
          rw [hyw j (by omega)]
          simp only [if_neg (show j ≠ i.val by omega)]
          exact hpend j (by omega)
    obtain ⟨y1, hy1, hy1w, hy10⟩ := hloop (⟨⟨1#usize, 4#usize⟩⟩, x)
      ⟨4#usize, rfl, by decide, by decide, by intro j hj hj4; simp at hj; omega,
       by intro j hj; rfl⟩
    -- final word 0
    obtain ⟨w0, hw0, hw0val⟩ : ∃ z : Std.U64, Array.index_usize y1.items 0#usize = ok z ∧ z.val = w x 0 := by
      have hlen : y1.items.val.length = 4 := by have := y1.items.property; simp at this ⊢
      obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec y1.items 0#usize (by simp [hlen]))
      refine ⟨z, hz, ?_⟩
      rw [hzval]; simpa [w, hlen] using hy10
    obtain ⟨z0, hz0, hz0val⟩ := shl64_ex w0 s hs
    obtain ⟨y, hy, hyw⟩ := array_update_eq y1 0#usize (by decide) z0
    have hywords : ∀ j, j < 4 → w y j = (w x j * 2^s.val) % 2^64 +
        (if j = 0 then 0 else w x (j-1) / 2^(64-s.val)) := by
      intro j hj
      rw [hyw j hj]
      by_cases hj0 : j = 0
      · subst hj0; simp [hz0val, hw0val]
      · simp only [show ¬ j = (0#usize).val by simp [hj0], if_false, if_neg hj0]
        exact hy1w j (by omega) hj
    refine ⟨y, ?_, ?_, hywords⟩
    · have hcond : ¬ s ≥ U64_RESOLUTION := by simp [U64_RESOLUTION]; omega
      have hloop0 : U256Muldiv.shift_left_loop0 s x = ok (s, x) := by
        unfold U256Muldiv.shift_left_loop0 Aeneas.Std.loop U256Muldiv.shift_left_loop0.body
        simp only [if_neg hcond]
        simp only [Aeneas.Std.bind_ok]
      have hcast : lift (UScalar.cast UScalarTy.U32 NUM_WORDS) = ok 4#u32 := by
        simp [NUM_WORDS, lift]
        ext
        simp [cast_usize_u32]
      obtain ⟨i1, hmul, hi1val⟩ : ∃ z : Std.U32, U64_RESOLUTION * 4#u32 = ok z ∧ z.val = 256 := by
        obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.mul_spec (x := U64_RESOLUTION) (y := 4#u32) (by simp [U64_RESOLUTION]; scalar_tac))
        exact ⟨z, hz, by simpa [U64_RESOLUTION] using hzval⟩
      have hge : ¬ s ≥ i1 := by simp [hi1val]; omega
      have hge2 : ¬ i1.val ≤ s.val := by simp [hi1val]; omega
      have hsne : s ≠ 0#u32 := by
        intro h; apply hs0; have := congrArg UScalar.val h; simpa using this
      have hrev : core.iter.traits.iterator.Iterator.rev.trait_default
            (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
            (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
            ⟨1#usize, NUM_WORDS⟩
          = ok ⟨⟨1#usize, 4#usize⟩⟩ := by
        simp [NUM_WORDS, core.iter.traits.iterator.Iterator.rev.trait_default,
          core.iter.traits.iterator.Iterator.rev.default]
      have hy1' : U256Muldiv.shift_left_loop1 ⟨⟨1#usize, 4#usize⟩⟩ s x
          = ok y1 := hy1
      simp [U256Muldiv.shift_left, copy_eq, hloop0, hcast, hmul, hge, hge2, if_neg hsne, hrev,
        hy1', hw0, hz0, hy,
        -U256Muldiv.shift_left_loop0.eq_1, -U256Muldiv.shift_left_loop1.eq_1,
        -Aeneas.Std.loop.eq_1]
    · -- value equation
      have h0 : w y 0 = (w x 0 * 2^s.val) % 2^64 := by simpa using hywords 0 (by omega)
      have h1 : w y 1 = (w x 1 * 2^s.val) % 2^64 + w x 0 / 2^(64-s.val) := by
        simpa using hywords 1 (by omega)
      have h2 : w y 2 = (w x 2 * 2^s.val) % 2^64 + w x 1 / 2^(64-s.val) := by
        simpa using hywords 2 (by omega)
      have h3 : w y 3 = (w x 3 * 2^s.val) % 2^64 + w x 2 / 2^(64-s.val) := by
        simpa using hywords 3 (by omega)
      have e0 := nat_word_shift (w x 0) s.val (by omega)
      have e1 := nat_word_shift (w x 1) s.val (by omega)
      have e2 := nat_word_shift (w x 2) s.val (by omega)
      have e3 := nat_word_shift (w x 3) s.val (by omega)
      have hsum : v x * 2^s.val = v y + 2^256 * (w x 3 / 2^(64-s.val)) := by
        rw [v_eq_w x, v_eq_w y, h0, h1, h2, h3]
        have hexp : (w x 0 + 2^64 * w x 1 + 2^128 * w x 2 + 2^192 * w x 3) * 2^s.val
            = w x 0 * 2^s.val + 2^64 * (w x 1 * 2^s.val) + 2^128 * (w x 2 * 2^s.val)
              + 2^192 * (w x 3 * 2^s.val) := by ring
        rw [hexp]; omega
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (v_bound y)]

theorem shift_right_spec (x : U) (s : Std.U32) (hs : s.val < 64) :
    ∃ y : U, U256Muldiv.shift_right x s = ok y ∧
      v y = v x / 2^s.val ∧
      ∀ j, j < 4 → w y j = w x j / 2^s.val +
        (if j = 3 then 0 else (w x (j+1) * 2^(64-s.val)) % 2^64) := by
  by_cases hs0 : s.val = 0
  · refine ⟨x, ?_, ?_, ?_⟩
    · have hcond : ¬ s ≥ U64_RESOLUTION := by simp [U64_RESOLUTION]; omega
      have hloop0 : U256Muldiv.shift_right_loop0 s x = ok (s, x) := by
        unfold U256Muldiv.shift_right_loop0 Aeneas.Std.loop U256Muldiv.shift_right_loop0.body
        simp only [if_neg hcond]
        simp only [Aeneas.Std.bind_ok]
      have hcast : lift (UScalar.cast UScalarTy.U32 NUM_WORDS) = ok 4#u32 := by
        simp [NUM_WORDS, lift]
        ext
        simp [cast_usize_u32]
      obtain ⟨i1, hmul, hi1val⟩ : ∃ z : Std.U32, U64_RESOLUTION * 4#u32 = ok z ∧ z.val = 256 := by
        obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.mul_spec (x := U64_RESOLUTION) (y := 4#u32) (by simp [U64_RESOLUTION]; scalar_tac))
        exact ⟨z, hz, by simpa [U64_RESOLUTION] using hzval⟩
      have hge : ¬ s ≥ i1 := by simp [hi1val]; omega
      have hge2 : ¬ i1.val ≤ s.val := by simp [hi1val]; omega
      have hseq : s = 0#u32 := by
        exact UScalar.eq_of_val_eq (by simp [hs0])
      simp [U256Muldiv.shift_right, copy_eq, hloop0, hcast, hmul, hge, hge2, if_pos hseq,
        -U256Muldiv.shift_right_loop0.eq_1, -Aeneas.Std.loop.eq_1]
    · rw [hs0]; simp
    · intro j hj
      rw [hs0]
      by_cases hj3 : j = 3
      · subst hj3; simp
      · have hmod : (w x (j+1) * 2^64) % 2^64 = 0 := by
          rw [Nat.mul_comm]; exact Nat.mul_mod_right _ _
        simp [hj3, hmod]
  · have hspos : 0 < s.val := by omega
    have hloop : ∀ (st : (core.ops.range.Range Std.Usize) × U),
        (∃ e : Std.Usize, st.1 = ⟨e, 3#usize⟩ ∧ e.val ≤ 3 ∧
          (∀ j, j < e.val → w st.2 j = w x j / 2^s.val + (w x (j+1) * 2^(64-s.val)) % 2^64) ∧
          (∀ j, e.val ≤ j → w st.2 j = w x j)) →
        ∃ y, U256Muldiv.shift_right_loop1 st.1 s st.2 = ok y ∧
          (∀ j, j < 3 → w y j = w x j / 2^s.val + (w x (j+1) * 2^(64-s.val)) % 2^64) ∧
          w y 3 = w x 3 := by
      intro st hinv
      unfold U256Muldiv.shift_right_loop1
      apply loop_exists _
        (fun st : (core.ops.range.Range Std.Usize) × U =>
          ∃ e : Std.Usize, st.1 = ⟨e, 3#usize⟩ ∧ e.val ≤ 3 ∧
          (∀ j, j < e.val → w st.2 j = w x j / 2^s.val + (w x (j+1) * 2^(64-s.val)) % 2^64) ∧
          (∀ j, e.val ≤ j → w st.2 j = w x j))
        (fun y : U => (∀ j, j < 3 → w y j = w x j / 2^s.val + (w x (j+1) * 2^(64-s.val)) % 2^64) ∧
          w y 3 = w x 3)
        (fun st => 3 - st.1.start.val) _ st hinv
      rintro ⟨it, result⟩ ⟨e, rfl, he3, hdone, hpend⟩
      unfold U256Muldiv.shift_right_loop1.body
      by_cases he : e.val = 3
      · refine ⟨.done result, by simp [fwd_next_none e 3#usize (by simp [he])], ?_, hpend 3 (by omega)⟩
        intro j hj
        exact hdone j (by omega)
      · obtain ⟨e', he'val, hnext⟩ := fwd_next e 3#usize (by simp; omega)
        have he4 : e.val < 4 := by omega
        obtain ⟨wi, hwi, hwival⟩ : ∃ z : Std.U64, Array.index_usize result.items e = ok z ∧ z.val = w x e.val := by
          have hlen : result.items.val.length = 4 := by have := result.items.property; simp at this ⊢
          obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec result.items e (by simp [hlen, he4]))
          refine ⟨z, hz, ?_⟩
          rw [hzval]
          have : w result e.val = w x e.val := hpend e.val (le_refl _)
          simpa [w, hlen, he4] using this
        obtain ⟨z1, hz1, hz1val⟩ := shr64_ex wi s hs
        obtain ⟨ep1, hep1, hep1val⟩ := add_usize_ex e 1#usize (by simp; omega)
        obtain ⟨wip1, hwip1, hwip1val⟩ : ∃ z : Std.U64, Array.index_usize result.items ep1 = ok z ∧ z.val = w x (e.val + 1) := by
          have hlen : result.items.val.length = 4 := by have := result.items.property; simp at this ⊢
          have hep1v : ep1.val = e.val + 1 := by simpa using hep1val
          obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec result.items ep1 (by simp [hlen, hep1v]; omega))
          refine ⟨z, hz, ?_⟩
          simp only [hzval, hep1v]
          have hw : w result (e.val + 1) = w x (e.val + 1) := hpend _ (by omega)
          unfold w at hw
          rw [List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem (show e.val + 1 < result.items.val.length by
              rw [hlen]; omega)] at hw
          simpa [w] using hw
        obtain ⟨s', hs', hs'val⟩ := sub_ex U64_RESOLUTION s (by simp [U64_RESOLUTION]; omega)
        obtain ⟨z2, hz2, hz2val⟩ := shl64_ex wip1 s' (by
          have : s'.val = 64 - s.val := by simpa [U64_RESOLUTION] using hs'val
          omega)
        obtain ⟨y, hy, hyw⟩ := array_update_eq result e he4 (z1 ||| z2)
        refine ⟨.cont (⟨e', 3#usize⟩, y), by
          simp [hnext, hwi, hz1, hep1, hwip1, hs', hz2, hy, lift],
          ⟨e', rfl, by omega, ?_, ?_⟩, by simp; omega⟩
        · intro j hj
          rw [hyw j (by omega)]
          by_cases hje : j = e.val
          · subst hje
            simp only [if_pos rfl]
            simp only [UScalar.val_or, hz1val, hz2val, hwival, hwip1val]
            have hs'v : s'.val = 64 - s.val := by simpa [U64_RESOLUTION] using hs'val
            rw [hs'v]
            exact or_shift_right_word _ _ _ hspos hs (w_bound x _)
          · simp only [if_neg hje]
            exact hdone j (by omega)
        · intro j hj
          by_cases hj4 : j < 4
          · rw [hyw j hj4]
            simp only [if_neg (show j ≠ e.val by omega)]
            exact hpend j (by omega)
          · -- j ≥ 4: w is default word; both sides equal since lists length 4
            have h1 : w y j = 0 := by
              simp [w, List.getElem!_eq_getElem?_getD, show y.items.val.length = 4 from by
                have := y.items.property; simp at this ⊢, hj4]
            have h2 : w x j = 0 := by
              simp [w, List.getElem!_eq_getElem?_getD, show x.items.val.length = 4 from by
                have := x.items.property; simp at this ⊢, hj4]
            rw [h1, h2]
    obtain ⟨y1, hy1, hy1w, hy13⟩ := hloop (⟨0#usize, 3#usize⟩, x)
      ⟨0#usize, rfl, by decide, by intro j hj; simp at hj, by intro j hj; rfl⟩
    obtain ⟨w3, hw3, hw3val⟩ : ∃ z : Std.U64, Array.index_usize y1.items 3#usize = ok z ∧ z.val = w x 3 := by
      have hlen : y1.items.val.length = 4 := by have := y1.items.property; simp at this ⊢
      obtain ⟨z, hz, hzval⟩ := spec_ok_exists (Array.index_usize_spec y1.items 3#usize (by simp [hlen]))
      refine ⟨z, hz, ?_⟩
      rw [hzval]; simpa [w, hlen] using hy13
    obtain ⟨z3, hz3, hz3val⟩ := shr64_ex w3 s hs
    obtain ⟨y, hy, hyw⟩ := array_update_eq y1 3#usize (by decide) z3
    have hywords : ∀ j, j < 4 → w y j = w x j / 2^s.val +
        (if j = 3 then 0 else (w x (j+1) * 2^(64-s.val)) % 2^64) := by
      intro j hj
      rw [hyw j hj]
      by_cases hj3 : j = 3
      · subst hj3; simp [hz3val, hw3val]
      · simp only [show ¬ j = (3#usize).val by simp [hj3], if_false, if_neg hj3]
        exact hy1w j (by omega)
    refine ⟨y, ?_, ?_, hywords⟩
    · have hcond : ¬ s ≥ U64_RESOLUTION := by simp [U64_RESOLUTION]; omega
      have hloop0 : U256Muldiv.shift_right_loop0 s x = ok (s, x) := by
        unfold U256Muldiv.shift_right_loop0 Aeneas.Std.loop U256Muldiv.shift_right_loop0.body
        simp only [if_neg hcond]
        simp only [Aeneas.Std.bind_ok]
      have hcast : lift (UScalar.cast UScalarTy.U32 NUM_WORDS) = ok 4#u32 := by
        simp [NUM_WORDS, lift]
        ext
        simp [cast_usize_u32]
      obtain ⟨i1, hmul, hi1val⟩ : ∃ z : Std.U32, U64_RESOLUTION * 4#u32 = ok z ∧ z.val = 256 := by
        obtain ⟨z, hz, hzval⟩ := spec_ok_exists (UScalar.mul_spec (x := U64_RESOLUTION) (y := 4#u32) (by simp [U64_RESOLUTION]; scalar_tac))
        exact ⟨z, hz, by simpa [U64_RESOLUTION] using hzval⟩
      have hge : ¬ s ≥ i1 := by simp [hi1val]; omega
      have hge2 : ¬ i1.val ≤ s.val := by simp [hi1val]; omega
      have hsne : s ≠ 0#u32 := by
        intro h; apply hs0; have := congrArg UScalar.val h; simpa using this
      have hi2 : NUM_WORDS - 1#usize = ok 3#usize := by
        obtain ⟨z, hz, hzval⟩ := sub_ex NUM_WORDS 1#usize (by simp [NUM_WORDS])
        rw [hz]; congr 1; apply UScalar.eq_of_val_eq; simp [NUM_WORDS] at hzval ⊢; omega
      have hy1' : U256Muldiv.shift_right_loop1 ⟨0#usize, 3#usize⟩ s x
          = ok y1 := hy1
      simp [U256Muldiv.shift_right, copy_eq, hloop0, hcast, hmul, hge, hge2, if_neg hsne, hi2,
        hy1', hw3, hz3, hy,
        -U256Muldiv.shift_right_loop0.eq_1, -U256Muldiv.shift_right_loop1.eq_1,
        -Aeneas.Std.loop.eq_1]
    · have h0 : w y 0 = w x 0 / 2^s.val + (w x 1 * 2^(64-s.val)) % 2^64 := by
        simpa using hywords 0 (by omega)
      have h1 : w y 1 = w x 1 / 2^s.val + (w x 2 * 2^(64-s.val)) % 2^64 := by
        simpa using hywords 1 (by omega)
      have h2 : w y 2 = w x 2 / 2^s.val + (w x 3 * 2^(64-s.val)) % 2^64 := by
        simpa using hywords 2 (by omega)
      have h3 : w y 3 = w x 3 / 2^s.val := by simpa using hywords 3 (by omega)
      have e1 := nat_word_shift (w x 1) (64-s.val) (by omega)
      have e2 := nat_word_shift (w x 2) (64-s.val) (by omega)
      have e3 := nat_word_shift (w x 3) (64-s.val) (by omega)
      rw [show 64 - (64-s.val) = s.val by omega] at e1 e2 e3
      have d0 : w x 0 = 2^s.val * (w x 0 / 2^s.val) + w x 0 % 2^s.val :=
        (Nat.div_add_mod _ _).symm
      have d1 : w x 1 = 2^s.val * (w x 1 / 2^s.val) + w x 1 % 2^s.val :=
        (Nat.div_add_mod _ _).symm
      have d2 : w x 2 = 2^s.val * (w x 2 / 2^s.val) + w x 2 % 2^s.val :=
        (Nat.div_add_mod _ _).symm
      have d3 : w x 3 = 2^s.val * (w x 3 / 2^s.val) + w x 3 % 2^s.val :=
        (Nat.div_add_mod _ _).symm
      have htu : 2^s.val * 2^(64-s.val) = 2^64 := by rw [← pow_add]; congr 1; omega
      have hsum : v x = 2^s.val * v y + w x 0 % 2^s.val := by
        have te1 : 2^s.val * ((w x 1 * 2^(64-s.val)) % 2^64)
            + 2^64 * (2^s.val * (w x 1 / 2^s.val)) = 2^64 * w x 1 := by
          calc 2^s.val * ((w x 1 * 2^(64-s.val)) % 2^64)
                + 2^64 * (2^s.val * (w x 1 / 2^s.val))
              = 2^s.val * ((w x 1 * 2^(64-s.val)) % 2^64 + 2^64 * (w x 1 / 2^s.val)) := by ring
            _ = 2^s.val * (w x 1 * 2^(64-s.val)) := by rw [← e1]
            _ = 2^64 * w x 1 := by
                rw [show 2^s.val * (w x 1 * 2^(64-s.val))
                  = (2^s.val * 2^(64-s.val)) * w x 1 by ring, htu]
        have te2 : 2^s.val * ((w x 2 * 2^(64-s.val)) % 2^64)
            + 2^64 * (2^s.val * (w x 2 / 2^s.val)) = 2^64 * w x 2 := by
          calc 2^s.val * ((w x 2 * 2^(64-s.val)) % 2^64)
                + 2^64 * (2^s.val * (w x 2 / 2^s.val))
              = 2^s.val * ((w x 2 * 2^(64-s.val)) % 2^64 + 2^64 * (w x 2 / 2^s.val)) := by ring
            _ = 2^s.val * (w x 2 * 2^(64-s.val)) := by rw [← e2]
            _ = 2^64 * w x 2 := by
                rw [show 2^s.val * (w x 2 * 2^(64-s.val))
                  = (2^s.val * 2^(64-s.val)) * w x 2 by ring, htu]
        have te3 : 2^s.val * ((w x 3 * 2^(64-s.val)) % 2^64)
            + 2^64 * (2^s.val * (w x 3 / 2^s.val)) = 2^64 * w x 3 := by
          calc 2^s.val * ((w x 3 * 2^(64-s.val)) % 2^64)
                + 2^64 * (2^s.val * (w x 3 / 2^s.val))
              = 2^s.val * ((w x 3 * 2^(64-s.val)) % 2^64 + 2^64 * (w x 3 / 2^s.val)) := by ring
            _ = 2^s.val * (w x 3 * 2^(64-s.val)) := by rw [← e3]
            _ = 2^64 * w x 3 := by
                rw [show 2^s.val * (w x 3 * 2^(64-s.val))
                  = (2^s.val * 2^(64-s.val)) * w x 3 by ring, htu]
        rw [v_eq_w x, v_eq_w y, h0, h1, h2, h3]
        have hexp : 2^s.val * (w x 0 / 2^s.val + (w x 1 * 2^(64-s.val)) % 2^64
              + 2^64 * (w x 1 / 2^s.val + (w x 2 * 2^(64-s.val)) % 2^64)
              + 2^128 * (w x 2 / 2^s.val + (w x 3 * 2^(64-s.val)) % 2^64)
              + 2^192 * (w x 3 / 2^s.val))
            = 2^s.val * (w x 0 / 2^s.val)
              + 2^s.val * ((w x 1 * 2^(64-s.val)) % 2^64)
              + 2^64 * (2^s.val * (w x 1 / 2^s.val))
              + 2^64 * (2^s.val * ((w x 2 * 2^(64-s.val)) % 2^64))
              + 2^128 * (2^s.val * (w x 2 / 2^s.val))
              + 2^128 * (2^s.val * ((w x 3 * 2^(64-s.val)) % 2^64))
              + 2^192 * (2^s.val * (w x 3 / 2^s.val)) := by ring
        rw [hexp]; nlinarith [te1, te2, te3, d0, d1, d2, d3]
      have hmod : w x 0 % 2^s.val < 2^s.val := Nat.mod_lt _ (by positivity)
      have hpos : 0 < 2^s.val := by positivity
      rw [hsum, Nat.add_comm (2^s.val * v y) _, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt hmod, zero_add]


theorem mul_u128_ex (a b : Std.U128) (h : a.val * b.val < 2^128) :
    ∃ z, a * b = ok z ∧ z.val = a.val * b.val := by
  have hmax : UScalar.max UScalarTy.U128 = 2^128 - 1 := by scalar_tac
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists
    (UScalar.mul_spec (x := a) (y := b) (by omega))
  exact ⟨z, hz, hzval⟩
theorem div_u128_ex (a b : Std.U128) (hb : b.val ≠ 0) :
    ∃ z, a / b = ok z ∧ z.val = a.val / b.val := by
  obtain ⟨z, hz, hval, -⟩ := UScalar.div_bv_spec a hb
  exact ⟨z, hz, hval⟩
theorem rem_u128_ex (a b : Std.U128) (hb : b.val ≠ 0) :
    ∃ z, a % b = ok z ∧ z.val = a.val % b.val := by
  have hspec := UScalar.rem_bv_spec a hb
  obtain ⟨z, hz, hval⟩ := spec_ok_exists hspec
  exact ⟨z, hz, hval.1⟩

def low (x : U) : Nat → Nat
  | 0 => 0
  | e+1 => low x e + w x e * 2^(64*e)
theorem low_succ (x : U) (e : Nat) : low x (e+1) = low x e + w x e * 2^(64*e) := rfl
theorem low_four (x : U) : low x 4 = v x := by
  simp [low, v_eq_w]; ring
theorem low_eq_v_of_zero_above (x : U) (e : Nat) (he : e ≤ 4)
    (hz : ∀ i, e ≤ i → i < 4 → w x i = 0) : low x e = v x := by
  have hcases : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  · simp [low, v_eq_w, hz 0 (by omega) (by omega), hz 1 (by omega) (by omega),
      hz 2 (by omega) (by omega), hz 3 (by omega) (by omega)]
  · simp [low, v_eq_w, hz 1 (by omega) (by omega), hz 2 (by omega) (by omega),
      hz 3 (by omega) (by omega)]
  · simp [low, v_eq_w, hz 2 (by omega) (by omega), hz 3 (by omega) (by omega)]; ring
  · simp [low, v_eq_w, hz 3 (by omega) (by omega)]; ring
  · exact low_four x
theorem v_lt_pow_of_zero_above (x : U) (k : Nat) (hk : k ≤ 4)
    (hz : ∀ i, k ≤ i → i < 4 → w x i = 0) : v x < 2^(64*k) := by
  have h0 := w_bound x 0; have h1 := w_bound x 1
  have h2 := w_bound x 2; have h3 := w_bound x 3
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  · simp [v_eq_w, hz 0 (by omega) (by omega), hz 1 (by omega) (by omega),
      hz 2 (by omega) (by omega), hz 3 (by omega) (by omega)]
  · simp [v_eq_w, hz 1 (by omega) (by omega), hz 2 (by omega) (by omega),
      hz 3 (by omega) (by omega)]; omega
  · simp [v_eq_w, hz 2 (by omega) (by omega), hz 3 (by omega) (by omega)]
    nlinarith [h0, h1]
  · simp [v_eq_w, hz 3 (by omega) (by omega)]
    nlinarith [h0, h1, h2]
  · simp [v_eq_w]; nlinarith [h0, h1, h2, h3]
theorem pow_le_v_of_word_ne (x : U) (k : Nat) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (hne : w x (k-1) ≠ 0) : 2^(64*(k-1)) ≤ v x := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hcases with rfl|rfl|rfl|rfl <;> simp [v_eq_w] at hne ⊢ <;> omega
theorem v_pos_of_num (x : U) (k : Nat) (hk : 1 ≤ k) (hk4 : k ≤ 4)
    (hne : w x (k-1) ≠ 0) : 0 < v x := by
  have h := pow_le_v_of_word_ne x k hk hk4 hne
  have : 0 < 2^(64*(k-1)) := by positivity
  omega
theorem v_eq_zero_of_zero_above (x : U)
    (hz : ∀ i, 0 ≤ i → i < 4 → w x i = 0) : v x = 0 := by
  have h := v_lt_pow_of_zero_above x 0 (by omega) hz
  simp at h; omega
-- divisor one word loop
theorem div_loop0_spec (d n q0 : U) (e : Std.Usize) (he : e.val ≤ 4)
    (hD : w d 0 ≠ 0) (hq0 : ∀ j, j < e.val → w q0 j = 0)
    (hinit : v n = v q0 * w d 0 + low n e.val) :
    ∃ q k, U256Muldiv.div_loop0 ⟨⟨0#usize, e⟩⟩ d n q0 0#u128
        = ok (q, k) ∧
      v n = v q * w d 0 + k.val ∧ k.val < w d 0 := by
  have hDlt : w d 0 < 2^64 := w_bound d 0
  have hloop : ∀ (st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U × Std.U128),
      (∃ e : Std.Usize, st.1 = ⟨⟨0#usize, e⟩⟩ ∧ e.val ≤ 4 ∧
        st.2.2.val < w d 0 ∧
        v n = v st.2.1 * w d 0 + st.2.2.val * 2^(64*e.val) + low n e.val ∧
        ∀ j, j < e.val → w st.2.1 j = 0) →
      ∃ q k, U256Muldiv.div_loop0 st.1 d n st.2.1 st.2.2 = ok (q, k) ∧
        v n = v q * w d 0 + k.val ∧ k.val < w d 0 := by
    intro st hinv
    unfold U256Muldiv.div_loop0
    obtain ⟨⟨q, k⟩, hqk, hpost⟩ := loop_exists (fun st => U256Muldiv.div_loop0.body d n st.1 st.2.1 st.2.2)
      (fun st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U × Std.U128 =>
        ∃ e : Std.Usize, st.1 = ⟨⟨0#usize, e⟩⟩ ∧ e.val ≤ 4 ∧
        st.2.2.val < w d 0 ∧
        v n = v st.2.1 * w d 0 + st.2.2.val * 2^(64*e.val) + low n e.val ∧
        ∀ j, j < e.val → w st.2.1 j = 0)
      (fun p : U × Std.U128 => v n = v p.1 * w d 0 + p.2.val ∧ p.2.val < w d 0)
      (fun st => st.1.iter.end.val) (by

      rintro ⟨it, quot, kk⟩ ⟨e, rfl, he4, hkD, heq, hqz⟩
      dsimp only
      unfold U256Muldiv.div_loop0.body
      by_cases he0 : e.val = 0
      · refine ⟨.done (quot, kk), by simp [rev_next_none 0#usize e (by simp [he0])], ?_⟩
        simp [he0, low] at heq
        exact ⟨by simpa using heq, hkD⟩
      · obtain ⟨j, hjval, hnext⟩ := rev_next 0#usize e (by simp; omega)
        have hj4 : j.val < 4 := by omega
        have hje : e.val = j.val + 1 := by omega
        obtain ⟨lok, hlok, hlokval⟩ := lo_eq kk
        obtain ⟨wnj, hwnj, hwnjval⟩ := get_word_eq n j hj4
        obtain ⟨d1, hd1, hd1val⟩ := hi_lo_eq lok wnj
        obtain ⟨d2, hd2, hd2val⟩ := get_word_u128_eq d 0#usize (by decide)
        have hd1v : d1.val = kk.val * 2^64 + w n j.val := by
          rw [hd1val, hlokval, hwnjval, Nat.mod_eq_of_lt (lt_trans hkD hDlt)]
        have hd2v : d2.val = w d 0 := by simpa using hd2val
        obtain ⟨q, hq, hqval⟩ := div_u128_ex d1 d2 (by rw [hd2v]; exact hD)
        have hqD : q.val * w d 0 + d1.val % w d 0 = d1.val := by
          rw [hqval, hd2v]
          have hdm := Nat.div_add_mod d1.val (w d 0)
          rw [Nat.mul_comm] at hdm; exact hdm
        have hk1lt : d1.val % w d 0 < w d 0 := Nat.mod_lt _ (by omega)
        have hqlt : q.val < 2^64 := by
          have h1 : d1.val < w d 0 * 2^64 := by
            rw [hd1v]; nlinarith [hkD, w_bound n j.val, hDlt]
          rw [hqval, hd2v]
          exact Nat.div_lt_of_lt_mul (by nlinarith [h1])
        obtain ⟨i2, hi2, hi2val⟩ := mul_u128_ex d2 q (by
          rw [hd2v, Nat.mul_comm]; have hb := u128_bound d1; omega)
        obtain ⟨k1, hk1, hk1val⟩ := sub_ex d1 i2 (by
          rw [hi2val, hd2v, Nat.mul_comm]; omega)
        have hk1v : k1.val = d1.val % w d 0 := by
          rw [hk1val, hi2val, hd2v, Nat.mul_comm (w d 0) q.val]; omega
        obtain ⟨loq, hloq, hloqval⟩ := lo_eq q
        have hloqv : loq.val = q.val := by rw [hloqval, Nat.mod_eq_of_lt hqlt]
        obtain ⟨quot', hquot', hquot'w, hquot'v⟩ := update_word_eq quot j hj4 loq
        have hvquot' : v quot' = v quot + q.val * 2^(64*j.val) := by
          have hz : w quot j.val = 0 := hqz j.val (by omega)
          rw [hz, hloqv] at hquot'v
          omega
        refine ⟨.cont (⟨⟨0#usize, j⟩⟩, quot', k1), by
          simp [hnext, hlok, hwnj, hd1, hd2, hq, hi2, hk1, hloq, hquot'],
          ⟨j, rfl, by omega, by rw [hk1v]; exact hk1lt, ?_, ?_⟩, by simp; omega⟩
        · have hpow : 2^(64*e.val) = 2^(64*j.val) * 2^64 := by
            rw [hje]; ring_nf
          have hlow : low n e.val = low n j.val + w n j.val * 2^(64*j.val) := by
            rw [hje]; exact low_succ n j.val
          have hprod : v quot' * w d 0
              = v quot * w d 0 + (q.val * w d 0) * 2^(64*j.val) := by
            rw [hvquot']; ring
          have hqD2 : (q.val * w d 0) * 2^(64*j.val)
              + (d1.val % w d 0) * 2^(64*j.val) = d1.val * 2^(64*j.val) := by
            rw [← add_mul, hqD]
          have hd1s : d1.val * 2^(64*j.val)
              = kk.val * 2^(64*e.val) + w n j.val * 2^(64*j.val) := by
            rw [hd1v, hpow]; ring
          have heq' : v n = v quot * w d 0 + kk.val * 2^(64*e.val) + low n e.val := heq
          rw [hprod, hk1v]
          omega
        · intro i hi
          rw [hquot'w i (by omega)]
          simp only [if_neg (show i ≠ j.val by omega)]
          exact hqz i (by omega)
      ) st hinv
    exact ⟨q, k, hqk, hpost.1, hpost.2⟩
  exact hloop (⟨⟨0#usize, e⟩⟩, q0, 0#u128)
    ⟨e, rfl, he, by simp; omega, by simpa [add_comm] using hinit, hq0⟩

theorem wrapping_sub_u128 (a b : Std.U128) :
    (core.num.U128.wrapping_sub a b).val = (a.val + 2^128 - b.val) % 2^128 := by
  simp [core.num.U128.wrapping_sub, show Std.U128.size = 2^128 by scalar_tac]
  have hb := u128_bound b; omega
theorem wrapping_sub_u64 (a b : Std.U64) :
    (core.num.U64.wrapping_sub a b).val = (a.val + 2^64 - b.val) % 2^64 := by
  simp [core.num.U64.wrapping_sub, show Std.U64.size = 2^64 by scalar_tac]
  have hb := u64_bound b; omega
theorem wrapping_add_u128 (a b : Std.U128) :
    (core.num.U128.wrapping_add a b).val = (a.val + b.val) % 2^128 := by
  simp [core.num.U128.wrapping_add, show Std.U128.size = 2^128 by scalar_tac]
theorem wrapping_mul_u128 (a b : Std.U128) :
    (core.num.U128.wrapping_mul a b).val = (a.val * b.val) % 2^128 := by
  simp [core.num.U128.wrapping_mul, show Std.U128.size = 2^128 by scalar_tac]
theorem lo_u128_eq (x : Std.U128) : ∃ z : Std.U128,
    orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x = ok z ∧
    z.val = x.val % 2^64 := by
  have hmaxeq : (UScalar.cast .U128 core.num.U64.MAX)
      = 18446744073709551615#u128 := by
    apply UScalar.eq_of_val_eq
    rw [cast_u64_u128]; decide
  refine ⟨x &&& 18446744073709551615#u128, by
    simp [orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128,
      U64_MAX, hmaxeq], ?_⟩
  simp only [UScalar.val_and]
  have hmax : (18446744073709551615#u128 : Std.U128).val = 2^64 - 1 := by decide
  rw [hmax, Nat.and_two_pow_sub_one_eq_mod]
theorem low_eq_of_words_eq (x y : U) (e : Nat)
    (h : ∀ i, i < e → w x i = w y i) : low x e = low y e := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [low_succ, low_succ, ih (fun i hi => h i (by omega)), h e (by omega)]
theorem v_eq_of_words_eq (x y : U) (h : ∀ i, i < 4 → w x i = w y i) : v x = v y := by
  rw [← low_four x, ← low_four y, low_eq_of_words_eq x y 4 h]

theorem div_loop_loop1_spec (j m : Std.Usize) (dividend divisor : U) (qhat : Std.U128)
    (hjm : j.val + m.val ≤ 4) (hq : qhat.val < 2^64) :
    ∃ dividend' k, div_loop_loop1 ⟨0#usize, m⟩ j dividend divisor qhat 0#u128
        = ok (dividend', k) ∧ k.val < 2^64 ∧
      low dividend' (j.val + m.val)
          + qhat.val * low divisor m.val * 2^(64*j.val)
        = low dividend (j.val + m.val) + k.val * 2^(64*(j.val + m.val)) ∧
      ∀ i, (i < j.val ∨ j.val + m.val ≤ i) → i < 4 → w dividend' i = w dividend i := by
  have hloop : ∀ (st : (core.ops.range.Range Std.Usize) × U × Std.U128),
      (∃ i : Std.Usize, st.1 = ⟨i, m⟩ ∧ i.val ≤ m.val ∧
        st.2.2.val < 2^64 ∧
        low st.2.1 (j.val + i.val)
            + qhat.val * low divisor i.val * 2^(64*j.val)
          = low dividend (j.val + i.val) + st.2.2.val * 2^(64*(j.val + i.val)) ∧
        ∀ t, (t < j.val ∨ j.val + i.val ≤ t) → t < 4 → w st.2.1 t = w dividend t) →
      ∃ dividend' k, div_loop_loop1 st.1 j st.2.1 divisor qhat st.2.2
          = ok (dividend', k) ∧ k.val < 2^64 ∧
        low dividend' (j.val + m.val)
            + qhat.val * low divisor m.val * 2^(64*j.val)
          = low dividend (j.val + m.val) + k.val * 2^(64*(j.val + m.val)) ∧
        ∀ t, (t < j.val ∨ j.val + m.val ≤ t) → t < 4 → w dividend' t = w dividend t := by
    intro st hinv
    unfold div_loop_loop1
    obtain ⟨⟨dividend', k⟩, hdk, hpost⟩ := loop_exists
      (fun st => div_loop_loop1.body j divisor qhat st.1 st.2.1 st.2.2)
      (fun st : (core.ops.range.Range Std.Usize) × U × Std.U128 =>
        ∃ i : Std.Usize, st.1 = ⟨i, m⟩ ∧ i.val ≤ m.val ∧
        st.2.2.val < 2^64 ∧
        low st.2.1 (j.val + i.val)
            + qhat.val * low divisor i.val * 2^(64*j.val)
          = low dividend (j.val + i.val) + st.2.2.val * 2^(64*(j.val + i.val)) ∧
        ∀ t, (t < j.val ∨ j.val + i.val ≤ t) → t < 4 → w st.2.1 t = w dividend t)
      (fun p : U × Std.U128 => p.2.val < 2^64 ∧
        low p.1 (j.val + m.val)
            + qhat.val * low divisor m.val * 2^(64*j.val)
          = low dividend (j.val + m.val) + p.2.val * 2^(64*(j.val + m.val)) ∧
        ∀ t, (t < j.val ∨ j.val + m.val ≤ t) → t < 4 → w p.1 t = w dividend t)
      (fun st => m.val - st.1.start.val) (by
      rintro ⟨it, cur, kk⟩ ⟨i, rfl, him, hk, heq, hwords⟩
      dsimp only
      unfold div_loop_loop1.body
      by_cases hi : i.val = m.val
      · refine ⟨.done (cur, kk), by simp [fwd_next_none i m (by simp [hi])], ?_⟩
        have heq' : low cur (j.val + i.val)
            + qhat.val * low divisor i.val * 2^(64*j.val)
          = low dividend (j.val + i.val) + kk.val * 2^(64*(j.val + i.val)) := heq
        rw [hi] at heq'
        exact ⟨hk, heq', fun t ht ht4 => hwords t (by omega) ht4⟩
      · obtain ⟨i', hi'val, hnext⟩ := fwd_next i m (by omega)
        have hi4 : i.val < 4 := by omega
        obtain ⟨divw, hdivw, hdivwval⟩ := get_word_u128_eq divisor i hi4
        obtain ⟨p, hp, hpval⟩ := mul_u128_ex qhat divw (by
          rw [hdivwval]; nlinarith [hq, w_bound divisor i.val])
        obtain ⟨ji, hji, hjival⟩ := add_usize_ex j i (by simp; omega)
        have hjiv : ji.val = j.val + i.val := by simpa using hjival
        have hji4 : ji.val < 4 := by omega
        obtain ⟨curw, hcurw, hcurwval⟩ := get_word_u128_eq cur ji hji4
        have hcurwv : curw.val = w dividend (j.val + i.val) := by
          rw [hcurwval, hjiv, hwords (j.val + i.val) (Or.inr (le_refl _)) (by omega)]
        obtain ⟨lop, hlop, hlopval⟩ := lo_u128_eq p
        obtain ⟨neww, hneww, hnewwval⟩ := lo_eq
          (core.num.U128.wrapping_sub
            (core.num.U128.wrapping_sub curw kk) lop)
        obtain ⟨cur', hcur', hcur'w, -⟩ := update_word_eq cur ji hji4 neww
        obtain ⟨pshr, hpshr, hpshrval⟩ := shr128_ex p U64_RESOLUTION (by simp [U64_RESOLUTION])
        have hpshrv : pshr.val = p.val / 2^64 := by
          rw [hpshrval]; simp [U64_RESOLUTION]
        obtain ⟨tshr, htshr, htshrval⟩ := shr128_ex
          (core.num.U128.wrapping_sub
            (core.num.U128.wrapping_sub curw kk) lop)
          U64_RESOLUTION (by simp [U64_RESOLUTION])
        have htshrv : tshr.val
            = (core.num.U128.wrapping_sub
                (core.num.U128.wrapping_sub curw kk) lop).val / 2^64 := by
          rw [htshrval]; simp [U64_RESOLUTION]
        refine ⟨.cont (⟨i', m⟩, cur',
            UScalar.cast .U128
              (core.num.U64.wrapping_sub (UScalar.cast .U64 pshr)
                (UScalar.cast .U64 tshr))), by
          simp [hnext, hdivw, hp, hji, hcurw, hlop, hneww, hcur', hpshr, htshr, lift],
          ⟨i', rfl, by omega, ?_, ?_, ?_⟩, by show m.val - i'.val < m.val - i.val; omega⟩
        · rw [cast_u64_u128]; exact u64_bound _
        · -- key equation
          set t := core.num.U128.wrapping_sub
            (core.num.U128.wrapping_sub curw kk) lop with ht
          have htval : t.val
              = (curw.val + 2^128 - kk.val - lop.val) % 2^128 := by
            rw [ht, wrapping_sub_u128, wrapping_sub_u128]
            have h2 : lop.val < 2^64 := by rw [hlopval]; exact Nat.mod_lt _ (by positivity)
            have h4 : curw.val < 2^64 := by rw [hcurwv]; exact w_bound _ _
            have hk' : kk.val < 2^64 := hk
            omega
          have hkey : kk.val + neww.val + qhat.val * w divisor i.val
              = w dividend (j.val + i.val)
                + (UScalar.cast .U128
                    (core.num.U64.wrapping_sub (UScalar.cast .U64 pshr)
                      (UScalar.cast .U64 tshr))).val * 2^64 := by
            have hlopeq : lop.val
                = (qhat.val * w divisor i.val) % 2^64 := by
              rw [hlopval, hpval, hdivwval]
            rw [cast_u64_u128, wrapping_sub_u64, cast_u128_u64, cast_u128_u64,
              hpshrv, htshrv, hnewwval, hpval, hdivwval]
            have hpdecomp : qhat.val * w divisor i.val
                = 2^64 * ((qhat.val * w divisor i.val) / 2^64)
                  + (qhat.val * w divisor i.val) % 2^64 :=
              (Nat.div_add_mod _ _).symm
            have htdecomp : t.val = 2^64 * (t.val / 2^64) + t.val % 2^64 :=
              (Nat.div_add_mod _ _).symm
            have hpb : (qhat.val * w divisor i.val) / 2^64 < 2^64 := by
              apply Nat.div_lt_of_lt_mul
              nlinarith [hq, w_bound divisor i.val]
            have hwb := w_bound dividend (j.val + i.val)
            have htb := u128_bound t
            have hk' : kk.val < 2^64 := hk
            have hdivb := w_bound divisor i.val
            have hpkk : qhat.val * w divisor i.val + kk.val ≤ 2^128 - 2^64 := by
              have hmul := Nat.mul_le_mul (Nat.le_sub_one_of_lt hq)
                (Nat.le_sub_one_of_lt hdivb)
              omega
            omega
          have heq' : low cur (j.val + i.val)
              + qhat.val * low divisor i.val * 2^(64*j.val)
            = low dividend (j.val + i.val) + kk.val * 2^(64*(j.val + i.val)) := heq
          have hlowcur' : low cur' (j.val + i.val) = low cur (j.val + i.val) := by
            apply low_eq_of_words_eq
            intro t ht
            rw [hcur'w t (by omega)]
            simp only [if_neg (show t ≠ ji.val by omega)]
          have hnewword : w cur' (j.val + i.val) = neww.val := by
            have := hcur'w (j.val + i.val) (by omega)
            rwa [hjiv, if_pos rfl] at this
          have hsucc1 : low cur' (j.val + i'.val)
              = low cur' (j.val + i.val)
                + neww.val * 2^(64*(j.val + i.val)) := by
            have h1 : j.val + i'.val = (j.val + i.val) + 1 := by omega
            rw [h1, low_succ, hnewword]
          have hsucc2 : low divisor i'.val
              = low divisor i.val + w divisor i.val * 2^(64*i.val) := by
            have h1 : i'.val = i.val + 1 := by omega
            rw [h1, low_succ]
          have hsucc3 : low dividend (j.val + i'.val)
              = low dividend (j.val + i.val)
                + w dividend (j.val + i.val) * 2^(64*(j.val + i.val)) := by
            have h1 : j.val + i'.val = (j.val + i.val) + 1 := by omega
            rw [h1, low_succ]
          have hpow : 2^(64*(j.val + i'.val)) = 2^(64*(j.val + i.val)) * 2^64 := by
            have h1 : j.val + i'.val = (j.val + i.val) + 1 := by omega
            rw [h1]; ring_nf
          have hscale : (qhat.val * w divisor i.val) * 2^(64*(j.val + i.val))
              = qhat.val * (w divisor i.val * 2^(64*i.val)) * 2^(64*j.val) := by
            rw [show 64 * (j.val + i.val) = 64 * j.val + 64 * i.val by ring, pow_add]
            ring
          have hkey2 : (kk.val + neww.val + qhat.val * w divisor i.val)
                * 2^(64*(j.val + i.val))
              = (w dividend (j.val + i.val)
                + (UScalar.cast .U128
                    (core.num.U64.wrapping_sub (UScalar.cast .U64 pshr)
                      (UScalar.cast .U64 tshr))).val * 2^64)
                * 2^(64*(j.val + i.val)) := by rw [hkey]
          rw [hsucc1, hsucc2, hsucc3, hpow, hlowcur']
          nlinarith [heq', hkey2, hscale]
        · intro t ht ht4
          rw [hcur'w t ht4]
          simp only [if_neg (show t ≠ ji.val by omega)]
          exact hwords t (by omega) ht4
      ) st hinv
    exact ⟨dividend', k, hdk, hpost.1, hpost.2.1, hpost.2.2⟩
  exact hloop (⟨0#usize, m⟩, dividend, 0#u128)
    ⟨0#usize, rfl, by simp, by simp, by simp [low], fun t ht ht4 => rfl⟩

theorem div_loop_loop2_spec (j m : Std.Usize) (dividend divisor : U) (t0 : Std.U128)
    (hjm : j.val + m.val ≤ 4) :
    ∃ dividend' k, div_loop_loop2 ⟨0#usize, m⟩ j dividend divisor 0#u128 t0
        = ok (dividend', k) ∧ k.val ≤ 1 ∧
      low dividend' (j.val + m.val) + k.val * 2^(64*(j.val + m.val))
        = low dividend (j.val + m.val) + low divisor m.val * 2^(64*j.val) ∧
      ∀ i, (i < j.val ∨ j.val + m.val ≤ i) → i < 4 → w dividend' i = w dividend i := by
  have hloop : ∀ (st : (core.ops.range.Range Std.Usize) × U × Std.U128 × Std.U128),
      (∃ i : Std.Usize, st.1 = ⟨i, m⟩ ∧ i.val ≤ m.val ∧
        st.2.2.1.val ≤ 1 ∧
        low st.2.1 (j.val + i.val) + st.2.2.1.val * 2^(64*(j.val + i.val))
          = low dividend (j.val + i.val) + low divisor i.val * 2^(64*j.val) ∧
        ∀ t, (t < j.val ∨ j.val + i.val ≤ t) → t < 4 → w st.2.1 t = w dividend t) →
      ∃ dividend' k, div_loop_loop2 st.1 j st.2.1 divisor st.2.2.1 st.2.2.2
          = ok (dividend', k) ∧ k.val ≤ 1 ∧
        low dividend' (j.val + m.val) + k.val * 2^(64*(j.val + m.val))
          = low dividend (j.val + m.val) + low divisor m.val * 2^(64*j.val) ∧
        ∀ t, (t < j.val ∨ j.val + m.val ≤ t) → t < 4 → w dividend' t = w dividend t := by
    intro st hinv
    unfold div_loop_loop2
    obtain ⟨⟨dividend', k⟩, hdk, hpost⟩ := loop_exists
      (fun st => div_loop_loop2.body j divisor st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun st : (core.ops.range.Range Std.Usize) × U × Std.U128 × Std.U128 =>
        ∃ i : Std.Usize, st.1 = ⟨i, m⟩ ∧ i.val ≤ m.val ∧
        st.2.2.1.val ≤ 1 ∧
        low st.2.1 (j.val + i.val) + st.2.2.1.val * 2^(64*(j.val + i.val))
          = low dividend (j.val + i.val) + low divisor i.val * 2^(64*j.val) ∧
        ∀ t, (t < j.val ∨ j.val + i.val ≤ t) → t < 4 → w st.2.1 t = w dividend t)
      (fun p : U × Std.U128 => p.2.val ≤ 1 ∧
        low p.1 (j.val + m.val) + p.2.val * 2^(64*(j.val + m.val))
          = low dividend (j.val + m.val) + low divisor m.val * 2^(64*j.val) ∧
        ∀ t, (t < j.val ∨ j.val + m.val ≤ t) → t < 4 → w p.1 t = w dividend t)
      (fun st => m.val - st.1.start.val) (by
      rintro ⟨it, cur, kk, tt⟩ ⟨i, rfl, him, hk, heq, hwords⟩
      dsimp only
      unfold div_loop_loop2.body
      by_cases hi : i.val = m.val
      · refine ⟨.done (cur, kk), by simp [fwd_next_none i m (by simp [hi])], ?_⟩
        have heq' : low cur (j.val + i.val) + kk.val * 2^(64*(j.val + i.val))
            = low dividend (j.val + i.val) + low divisor i.val * 2^(64*j.val) := heq
        rw [hi] at heq'
        exact ⟨hk, heq', fun t ht ht4 => hwords t (by omega) ht4⟩
      · obtain ⟨i', hi'val, hnext⟩ := fwd_next i m (by omega)
        have hi4 : i.val < 4 := by omega
        obtain ⟨ji, hji, hjival⟩ := add_usize_ex j i (by simp; omega)
        have hjiv : ji.val = j.val + i.val := by simpa using hjival
        have hji4 : ji.val < 4 := by omega
        obtain ⟨curw, hcurw, hcurwval⟩ := get_word_u128_eq cur ji hji4
        have hcurwv : curw.val = w dividend (j.val + i.val) := by
          rw [hcurwval, hjiv, hwords (j.val + i.val) (Or.inr (le_refl _)) (by omega)]
        obtain ⟨divw, hdivw, hdivwval⟩ := get_word_u128_eq divisor i hi4
        have hk' : kk.val ≤ 1 := hk
        set t1 := core.num.U128.wrapping_add
          (core.num.U128.wrapping_add curw divw) kk with ht1
        have ht1val : t1.val = w dividend (j.val + i.val) + w divisor i.val + kk.val := by
          rw [ht1, wrapping_add_u128, wrapping_add_u128, hcurwv, hdivwval]
          have h1 : (w dividend (j.val + i.val) + w divisor i.val) % 2^128
              = w dividend (j.val + i.val) + w divisor i.val := by
            apply Nat.mod_eq_of_lt
            have hb1 := w_bound dividend (j.val + i.val)
            have hb2 := w_bound divisor i.val
            exact Nat.lt_of_lt_of_le (by omega : w dividend (j.val + i.val)
              + w divisor i.val < 2^65) (by norm_num)
          rw [h1]
          apply Nat.mod_eq_of_lt
          have hb1 := w_bound dividend (j.val + i.val)
          have hb2 := w_bound divisor i.val
          exact Nat.lt_of_lt_of_le (by omega : w dividend (j.val + i.val)
            + w divisor i.val + kk.val < 2^65) (by norm_num)
        obtain ⟨neww, hneww, hnewwval⟩ := lo_eq t1
        obtain ⟨cur', hcur', hcur'w, -⟩ := update_word_eq cur ji hji4 neww
        obtain ⟨k1, hk1, hk1val⟩ := shr128_ex t1 U64_RESOLUTION (by simp [U64_RESOLUTION])
        have hk1v : k1.val = t1.val / 2^64 := by rw [hk1val]; simp [U64_RESOLUTION]
        refine ⟨.cont (⟨i', m⟩, cur', k1, t1), by
          simp [hnext, hji, hcurw, hdivw, hneww, hcur', hk1, lift, ← ht1],
          ⟨i', rfl, by omega, ?_, ?_, ?_⟩, by show m.val - i'.val < m.val - i.val; omega⟩
        · rw [hk1v, ht1val]
          have hb1 := w_bound dividend (j.val + i.val)
          have hb2 := w_bound divisor i.val
          omega
        · have heq' : low cur (j.val + i.val) + kk.val * 2^(64*(j.val + i.val))
              = low dividend (j.val + i.val) + low divisor i.val * 2^(64*j.val) := heq
          have hlowcur' : low cur' (j.val + i.val) = low cur (j.val + i.val) := by
            apply low_eq_of_words_eq
            intro t ht
            rw [hcur'w t (by omega)]
            simp only [if_neg (show t ≠ ji.val by omega)]
          have hnewword : w cur' (j.val + i.val) = neww.val := by
            have := hcur'w (j.val + i.val) (by omega)
            rwa [hjiv, if_pos rfl] at this
          have hsucc1 : low cur' (j.val + i'.val)
              = low cur' (j.val + i.val)
                + neww.val * 2^(64*(j.val + i.val)) := by
            have h1 : j.val + i'.val = (j.val + i.val) + 1 := by omega
            rw [h1, low_succ, hnewword]
          have hsucc2 : low divisor i'.val
              = low divisor i.val + w divisor i.val * 2^(64*i.val) := by
            have h1 : i'.val = i.val + 1 := by omega
            rw [h1, low_succ]
          have hsucc3 : low dividend (j.val + i'.val)
              = low dividend (j.val + i.val)
                + w dividend (j.val + i.val) * 2^(64*(j.val + i.val)) := by
            have h1 : j.val + i'.val = (j.val + i.val) + 1 := by omega
            rw [h1, low_succ]
          have hpow : 2^(64*(j.val + i'.val)) = 2^(64*(j.val + i.val)) * 2^64 := by
            have h1 : j.val + i'.val = (j.val + i.val) + 1 := by omega
            rw [h1]; ring_nf
          have hkey : neww.val + k1.val * 2^64
              = w dividend (j.val + i.val) + w divisor i.val + kk.val := by
            rw [hnewwval, hk1v, ht1val]
            omega
          have hscale : (w divisor i.val * 2^(64*i.val)) * 2^(64*j.val)
              = w divisor i.val * 2^(64*(j.val + i.val)) := by
            rw [show 64 * (j.val + i.val) = 64 * j.val + 64 * i.val by ring, pow_add]
            ring
          have hkey2 : (neww.val + k1.val * 2^64) * 2^(64*(j.val + i.val))
              = (w dividend (j.val + i.val) + w divisor i.val + kk.val)
                * 2^(64*(j.val + i.val)) := by rw [hkey]
          rw [hsucc1, hsucc2, hsucc3, hpow, hlowcur']
          nlinarith [heq', hkey2, hscale]
        · intro t ht ht4
          rw [hcur'w t ht4]
          simp only [if_neg (show t ≠ ji.val by omega)]
          exact hwords t (by omega) ht4
      ) st hinv
    exact ⟨dividend', k, hdk, hpost.1, hpost.2.1, hpost.2.2⟩
  exact hloop (⟨0#usize, m⟩, dividend, 0#u128, t0)
    ⟨0#usize, rfl, by simp, by simp, by simp [low], fun t ht ht4 => rfl⟩

theorem div_loop_loop0_spec (d1 d1_2 q0 r0 cmp1 cmp2 : Std.U128)
    (d0 u t A T : Nat)
    (hd1 : 2^63 ≤ d1.val) (hd1lt : d1.val < 2^64) (hd12 : d1_2.val < 2^64)
    (hu : u < 2^64)
    (hA : A = d1.val * 2^64 + d1_2.val) (hT : T = d0 * 2^64 + u)
    (hq0 : q0.val = d0 / d1.val) (hr0 : r0.val = d0 - d1.val * q0.val)
    (hcmp1 : cmp1.val = r0.val * 2^64 + u)
    (hcmp2 : cmp2.val = (q0.val * d1_2.val) % 2^128)
    (hq0le : q0.val ≤ 2^64 + 1) (ht : t < 2^64) (htq : t ≤ q0.val)
    (hd0lt : d0 < d1.val * 2^64 + 2^64)
    (htA : t * A ≤ T) :
    ∃ qhat, div_loop_loop0 d1 q0 r0 d1_2 cmp1 cmp2 = ok qhat ∧
      t ≤ qhat.val ∧ qhat.val < 2^64 ∧ qhat.val * A ≤ T ∧
      ∃ rhat, d0 = d1.val * qhat.val + rhat := by
  have hr0lt : r0.val < d1.val := by
    rw [hr0, hq0]
    have hdm := Nat.div_add_mod d0 d1.val
    have hmod : d0 % d1.val < d1.val := Nat.mod_lt _ (by omega)
    omega
  have hloop : ∀ (st : Std.U128 × Std.U128 × Std.U128 × Std.U128),
      (t ≤ st.1.val ∧ st.1.val ≤ q0.val ∧
        d0 = d1.val * st.1.val + st.2.1.val ∧ st.2.1.val < 2^64 ∧
        st.2.2.1.val = st.2.1.val * 2^64 + u ∧
        st.2.2.2.val = (st.1.val * d1_2.val) % 2^128) →
      ∃ qhat, div_loop_loop0 d1 st.1 st.2.1 d1_2 st.2.2.1 st.2.2.2 = ok qhat ∧
        t ≤ qhat.val ∧ qhat.val < 2^64 ∧ qhat.val * A ≤ T ∧
        ∃ rhat, d0 = d1.val * qhat.val + rhat := by
    intro st hinv
    unfold div_loop_loop0
    obtain ⟨qhat, hqhat, hpost⟩ := loop_exists
      (fun st => div_loop_loop0.body d1 d1_2 st.1 st.2.1 st.2.2.1 st.2.2.2)
      (fun st : Std.U128 × Std.U128 × Std.U128 × Std.U128 =>
        t ≤ st.1.val ∧ st.1.val ≤ q0.val ∧
        d0 = d1.val * st.1.val + st.2.1.val ∧ st.2.1.val < 2^64 ∧
        st.2.2.1.val = st.2.1.val * 2^64 + u ∧
        st.2.2.2.val = (st.1.val * d1_2.val) % 2^128)
      (fun qhat : Std.U128 => t ≤ qhat.val ∧ qhat.val < 2^64 ∧
        qhat.val * A ≤ T ∧ ∃ rhat, d0 = d1.val * qhat.val + rhat)
      (fun st => st.1.val) (by
      rintro ⟨q, r, c1, c2⟩ ⟨htq', hqq0, hd0eq, hrlt, hc1, hc2⟩
      have htq'' : t ≤ q.val := htq'
      have hqq0' : q.val ≤ q0.val := hqq0
      have hd0eq' : d0 = d1.val * q.val + r.val := hd0eq
      have hrlt' : r.val < 2^64 := hrlt
      have hc1' : c1.val = r.val * 2^64 + u := hc1
      have hc2' : c2.val = q.val * d1_2.val % 2^128 := hc2
      dsimp only
      unfold div_loop_loop0.body
      obtain ⟨hiq, hhiq, hhiqval⟩ := hi_eq q
      have hqA : q.val * A = (d1.val * q.val) * 2^64 + q.val * d1_2.val := by
        rw [hA]; ring
      by_cases hhi : hiq.val = 0
      · have hqlt : q.val < 2^64 := by
          rw [hhiqval] at hhi
          omega
        have hc2exact : c2.val = q.val * d1_2.val := by
          rw [hc2, Nat.mod_eq_of_lt]
          have hmul := Nat.mul_lt_mul'' hqlt hd12
          omega
        by_cases hcmp : c2.val > c1.val
        · have hqgt : q.val > t := by
            by_contra hle
            push_neg at hle
            have h1 : q.val * A ≤ t * A := Nat.mul_le_mul_right A hle
            rw [hc1', hc2exact] at hcmp
            have h2 : q.val * A > T := by
              have hd0s : (d1.val * q.val) * 2^64 + r.val * 2^64
                  = d0 * 2^64 := by
                have h := congrArg (· * 2^64) hd0eq'
                simp only [add_mul] at h
                exact h.symm
              rw [hT]
              linarith [hd0s, hqA, hcmp]
            linarith [h1, h2, htA]

          obtain ⟨q1, hq1, hq1val⟩ := sub_ex q 1#u128 (by simp; omega)
          have hq1v : q1.val = q.val - 1 := by simpa using hq1val
          obtain ⟨r1, hr1, hr1val⟩ := add_u128_ex r d1 (by omega)
          have hr1v : r1.val = r.val + d1.val := hr1val
          obtain ⟨hir1, hhir1, hhir1val⟩ := hi_eq r1
          have hd0eq1 : d0 = d1.val * q1.val + r1.val := by
            rw [hq1v, hr1v]
            have hdecomp : d1.val * (q.val - 1) = d1.val * q.val - d1.val := by
              rw [Nat.mul_sub, mul_one]
            have hge : d1.val ≤ d1.val * q.val :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          by_cases hhi1 : hir1.val = 0
          · have hr1lt : r1.val < 2^64 := by rw [hhir1val] at hhi1; omega
            obtain ⟨lor1, hlor1, hlor1val⟩ := lo_eq r1
            obtain ⟨loc1, hloc1, hloc1val⟩ := lo_eq c1
            obtain ⟨c11, hc11, hc11val⟩ := hi_lo_eq lor1 loc1
            have hc11v : c11.val = r1.val * 2^64 + u := by
              rw [hc11val, hlor1val, hloc1val, hc1,
                Nat.mod_eq_of_lt hr1lt,
                show (r.val * 2^64 + u) % 2^64 = u by
                  rw [Nat.mul_comm r.val (2^64), Nat.mul_add_mod, Nat.mod_eq_of_lt hu]]
            have hc2ge : d1_2.val ≤ c2.val := by
              by_cases hprod : q.val * d1_2.val < 2^128
              · rw [hc2, Nat.mod_eq_of_lt hprod]
                exact Nat.le_mul_of_pos_left _ (by omega)
              · have hqeq : q.val = 2^64 + 1 := by
                  by_contra hne
                  apply hprod
                  have hqle : q.val ≤ 2^64 := by omega
                  have hmul := Nat.mul_le_mul hqle (Nat.le_sub_one_of_lt hd12)
                  omega
                have hd12eq : d1_2.val = 2^64 - 1 := by
                  by_contra hne
                  apply hprod
                  rw [hqeq]
                  have hmul := Nat.mul_le_mul (le_refl (2^64 + 1))
                    (show d1_2.val ≤ 2^64 - 2 by omega)
                  omega
                have hprod : (2^64 + 1) * (2^64 - 1) = 2^128 - 1 := by
                  have h1 : (2^64 + 1) * (2^64 - 1)
                      = 2^64 * 2^64 - 1 := by
                    cases h : 2^64 with
                    | zero => simp
                    | succ n => simp [Nat.succ_mul, Nat.mul_succ]
                  rw [h1]
                  norm_num [pow_add]
                rw [hc2, hqeq, hd12eq, hprod,
                  Nat.mod_eq_of_lt (show 2^128 - 1 < 2^128 by omega)]
                norm_num
            obtain ⟨c21, hc21, hc21val⟩ := sub_ex c2 d1_2 hc2ge
            have hc21v : c21.val = (q1.val * d1_2.val) % 2^128 := by
              rw [hc21val, hq1v]
              have hdecomp : q.val * d1_2.val
                  = (q.val - 1) * d1_2.val + d1_2.val := by
                have h1 : (q.val - 1) * d1_2.val + d1_2.val
                    = q.val * d1_2.val := by
                  rw [Nat.sub_mul, one_mul,
                    Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
                exact h1.symm
              have hX : (q.val - 1) * d1_2.val < 2^128 := by
                have hmul := Nat.mul_le_mul (show q.val - 1 ≤ 2^64 by omega)
                  (Nat.le_sub_one_of_lt hd12)
                have hbound : 2^64 * (2^64 - 1) < 2^128 := by norm_num
                omega
              have hc2eq : c2.val = (q.val - 1) * d1_2.val + d1_2.val := by
                have hsumlt : (q.val - 1) * d1_2.val + d1_2.val < 2^128 := by
                  by_contra hge
                  push_neg at hge
                  have hmod : ((q.val - 1) * d1_2.val + d1_2.val) % 2^128
                      = (q.val - 1) * d1_2.val + d1_2.val - 2^128 := by
                    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
                  rw [hc2', hdecomp, hmod] at hc2ge
                  omega
                rw [hc2', hdecomp, Nat.mod_eq_of_lt hsumlt]
              rw [hc2eq]
              omega
            refine ⟨.cont (q1, r1, c11, c21), by
              simp [hhiq, hhi, hcmp, hq1, hr1, hhir1,
                hhi1,
                hlor1, hloc1, hc11, hc21],
              ⟨by show t ≤ q1.val; omega, by show q1.val ≤ q0.val; omega, hd0eq1, hr1lt, hc11v, hc21v⟩,
              by show q1.val < q.val; omega⟩
          · have hr1ge : 2^64 ≤ r1.val := by
              rw [hhir1val] at hhi1
              omega
            refine ⟨.done q1, by
              simp [hhiq, hhi, hcmp, hq1, hr1, hhir1,
                hhi1],
              by omega, by
                by_contra hge
                push_neg at hge
                have hmul := Nat.mul_le_mul_left d1.val hge
                omega, ?_, ⟨r1.val, hd0eq1⟩⟩
            have hq1A : q1.val * A
                = (d1.val * q1.val) * 2^64 + q1.val * d1_2.val := by
              rw [hA]; ring
            have hmul : q1.val * d1_2.val ≤ 2^64 * (2^64 - 1) :=
              Nat.mul_le_mul (by omega) (Nat.le_sub_one_of_lt hd12)
            have hd0s : (d1.val * q1.val) * 2^64 + r1.val * 2^64
                = d0 * 2^64 := by
              have h := congrArg (· * 2^64) hd0eq1
              simp only [add_mul] at h
              exact h.symm
            have hr1s : 2^128 ≤ r1.val * 2^64 := by
              have hmul := Nat.mul_le_mul_right (2^64) hr1ge
              omega
            rw [hT]; omega

        · refine ⟨.done q, by
            simp [hhiq, hhi, hcmp],
            htq', by omega, ?_, ⟨r.val, hd0eq⟩⟩
          rw [hc1', hc2exact] at hcmp
          have hd0s : (d1.val * q.val) * 2^64 + r.val * 2^64
                  = d0 * 2^64 := by
                have h := congrArg (· * 2^64) hd0eq'
                simp only [add_mul] at h
                exact h.symm
          rw [hT]
          linarith [hd0s, hqA, hcmp]
      · have hqgt : q.val > t := by
          rw [hhiqval] at hhi
          omega

        obtain ⟨q1, hq1, hq1val⟩ := sub_ex q 1#u128 (by simp; omega)
        have hq1v : q1.val = q.val - 1 := by simpa using hq1val
        obtain ⟨r1, hr1, hr1val⟩ := add_u128_ex r d1 (by omega)
        have hr1v : r1.val = r.val + d1.val := hr1val
        obtain ⟨hir1, hhir1, hhir1val⟩ := hi_eq r1
        have hd0eq1 : d0 = d1.val * q1.val + r1.val := by
          rw [hq1v, hr1v]
          have hdecomp : d1.val * (q.val - 1) = d1.val * q.val - d1.val := by
            rw [Nat.mul_sub, mul_one]
          have hge : d1.val ≤ d1.val * q.val :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        by_cases hhi1 : hir1.val = 0
        · have hr1lt : r1.val < 2^64 := by rw [hhir1val] at hhi1; omega
          obtain ⟨lor1, hlor1, hlor1val⟩ := lo_eq r1
          obtain ⟨loc1, hloc1, hloc1val⟩ := lo_eq c1
          obtain ⟨c11, hc11, hc11val⟩ := hi_lo_eq lor1 loc1
          have hc11v : c11.val = r1.val * 2^64 + u := by
            rw [hc11val, hlor1val, hloc1val, hc1,
              Nat.mod_eq_of_lt hr1lt,
              show (r.val * 2^64 + u) % 2^64 = u by
                rw [Nat.mul_comm r.val (2^64), Nat.mul_add_mod, Nat.mod_eq_of_lt hu]]
          have hc2ge : d1_2.val ≤ c2.val := by
            by_cases hprod : q.val * d1_2.val < 2^128
            · rw [hc2, Nat.mod_eq_of_lt hprod]
              exact Nat.le_mul_of_pos_left _ (by omega)
            · have hqeq : q.val = 2^64 + 1 := by
                by_contra hne
                apply hprod
                have hqle : q.val ≤ 2^64 := by omega
                have hmul := Nat.mul_le_mul hqle (Nat.le_sub_one_of_lt hd12)
                omega
              have hd12eq : d1_2.val = 2^64 - 1 := by
                by_contra hne
                apply hprod
                rw [hqeq]
                have hmul := Nat.mul_le_mul (le_refl (2^64 + 1))
                  (show d1_2.val ≤ 2^64 - 2 by omega)
                omega
              have hprod : (2^64 + 1) * (2^64 - 1) = 2^128 - 1 := by
                have h1 : (2^64 + 1) * (2^64 - 1)
                    = 2^64 * 2^64 - 1 := by
                  cases h : 2^64 with
                  | zero => simp
                  | succ n => simp [Nat.succ_mul, Nat.mul_succ]
                rw [h1]
                norm_num [pow_add]
              rw [hc2, hqeq, hd12eq, hprod,
                Nat.mod_eq_of_lt (show 2^128 - 1 < 2^128 by omega)]
              norm_num
          obtain ⟨c21, hc21, hc21val⟩ := sub_ex c2 d1_2 hc2ge
          have hc21v : c21.val = (q1.val * d1_2.val) % 2^128 := by
            rw [hc21val, hq1v]
            have hdecomp : q.val * d1_2.val
                = (q.val - 1) * d1_2.val + d1_2.val := by
              have h1 : (q.val - 1) * d1_2.val + d1_2.val
                  = q.val * d1_2.val := by
                rw [Nat.sub_mul, one_mul,
                  Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
              exact h1.symm
            have hX : (q.val - 1) * d1_2.val < 2^128 := by
              have hmul := Nat.mul_le_mul (show q.val - 1 ≤ 2^64 by omega)
                (Nat.le_sub_one_of_lt hd12)
              have hbound : 2^64 * (2^64 - 1) < 2^128 := by norm_num
              omega
            have hc2eq : c2.val = (q.val - 1) * d1_2.val + d1_2.val := by
              have hsumlt : (q.val - 1) * d1_2.val + d1_2.val < 2^128 := by
                by_contra hge
                push_neg at hge
                have hmod : ((q.val - 1) * d1_2.val + d1_2.val) % 2^128
                    = (q.val - 1) * d1_2.val + d1_2.val - 2^128 := by
                  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
                rw [hc2', hdecomp, hmod] at hc2ge
                omega
              rw [hc2', hdecomp, Nat.mod_eq_of_lt hsumlt]
            rw [hc2eq]
            omega
          refine ⟨.cont (q1, r1, c11, c21), by
            simp [hhiq, hhi, hq1, hr1, hhir1,
              hhi1,
              hlor1, hloc1, hc11, hc21],
            ⟨by show t ≤ q1.val; omega, by show q1.val ≤ q0.val; omega, hd0eq1, hr1lt, hc11v, hc21v⟩,
            by show q1.val < q.val; omega⟩
        · have hr1ge : 2^64 ≤ r1.val := by
            rw [hhir1val] at hhi1
            omega
          refine ⟨.done q1, by
            simp [hhiq, hhi, hq1, hr1, hhir1,
              hhi1],
            by omega, by
              by_contra hge
              push_neg at hge
              have hmul := Nat.mul_le_mul_left d1.val hge
              omega, ?_, ⟨r1.val, hd0eq1⟩⟩
          have hq1A : q1.val * A
              = (d1.val * q1.val) * 2^64 + q1.val * d1_2.val := by
            rw [hA]; ring
          have hmul : q1.val * d1_2.val ≤ 2^64 * (2^64 - 1) :=
            Nat.mul_le_mul (by omega) (Nat.le_sub_one_of_lt hd12)
          have hd0s : (d1.val * q1.val) * 2^64 + r1.val * 2^64
              = d0 * 2^64 := by
            have h := congrArg (· * 2^64) hd0eq1
            simp only [add_mul] at h
            exact h.symm
          have hr1s : 2^128 ≤ r1.val * 2^64 := by
            have hmul := Nat.mul_le_mul_right (2^64) hr1ge
            omega
          rw [hT]; omega

      ) st hinv
    exact ⟨qhat, hqhat, hpost⟩
  exact hloop (q0, r0, cmp1, cmp2)
    ⟨htq, le_refl _, by
      have hle : d1.val * q0.val ≤ d0 := by
        rw [hq0]; exact Nat.mul_div_le d0 d1.val
      rw [hr0]; exact (Nat.add_sub_cancel' hle).symm, lt_trans hr0lt hd1lt, hcmp1, hcmp2⟩

theorem low_lt (x : U) (e : Nat) : low x e < 2^(64*e) := by
  induction e with
  | zero => simp [low]
  | succ e ih =>
    rw [low_succ]
    have hb := w_bound x e
    have hpow : 2^(64*(e+1)) = 2^(64*e) * 2^64 := by ring_nf
    rw [hpow]
    nlinarith only [ih, hb]
theorem low_add_decomp (x : U) (a b : Nat) :
    ∃ s, s < 2^(64*b) ∧ low x (a+b) = low x a + s * 2^(64*a) := by
  induction b with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ b ih =>
    obtain ⟨s, hs, hlow⟩ := ih
    refine ⟨s + w x (a+b) * 2^(64*b), ?_, ?_⟩
    · have hb := w_bound x (a+b)
      have hpow : 2^(64*(b+1)) = 2^(64*b) * 2^64 := by ring_nf
      rw [hpow]
      nlinarith only [hs, hb]
    · have h1 : a + (b+1) = (a+b) + 1 := by omega
      rw [h1, low_succ, hlow]
      have hpow : 2^(64*(a+b)) = 2^(64*a) * 2^(64*b) := by
        rw [show 64*(a+b) = 64*a + 64*b by ring, pow_add]
      rw [hpow]
      ring
theorem low_eq_v_of_above_zero (x : U) (m : Nat) (hm : m ≤ 4)
    (hz : ∀ i, m ≤ i → i < 4 → w x i = 0) : low x m = v x :=
  low_eq_v_of_zero_above x m hm hz
theorem v_lt_pow_of_above_zero (x : U) (m : Nat) (hm : m ≤ 4)
    (hz : ∀ i, m ≤ i → i < 4 → w x i = 0) : v x < 2^(64*m) :=
  v_lt_pow_of_zero_above x m hm hz

def seg (x : U) (a : Nat) : Nat → Nat
  | 0 => 0
  | b+1 => seg x a b + w x (a+b) * 2^(64*b)
theorem low_add_seg (x : U) (a b : Nat) :
    low x (a+b) = low x a + seg x a b * 2^(64*a) := by
  induction b with
  | zero => simp [seg]
  | succ b ih =>
    have h1 : a + (b+1) = (a+b) + 1 := by omega
    rw [h1, low_succ, ih]
    have hp : 2^(64*(a+b)) = 2^(64*a) * 2^(64*b) := by
      rw [← pow_add]; congr 1; ring
    rw [hp]
    simp only [seg]
    ring
theorem seg_eq_of_words_eq (x y : U) (a b : Nat)
    (h : ∀ i, a ≤ i → i < a+b → w x i = w y i) : seg x a b = seg y a b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp only [seg]
    rw [ih (fun i hi1 hi2 => h i hi1 (by omega)),
      h (a+b) (by omega) (by omega)]
theorem seg_lt (x : U) (a b : Nat) : seg x a b < 2^(64*b) := by
  obtain ⟨s, hs, hlow⟩ := low_add_decomp x a b
  have hseg : seg x a b = s := by
    have h := low_add_seg x a b
    have hpos : 0 < 2^(64*a) := by positivity
    have heq : seg x a b * 2^(64*a) = s * 2^(64*a) := by omega
    exact Nat.mul_right_cancel hpos heq
  rw [hseg]; exact hs

theorem ext_eq_low_add_seg (dividend : U) (carry : Std.U64) (j m head seglow S : Nat)
    (hjm : j + m ≤ 4)
    (hhead : head = if j + m = 4 then carry.val else w dividend (j + m))
    (hS : S = head * 2^(64*m) + seglow)
    (hseglow : low dividend (j + m) = low dividend j + seglow * 2^(64*j))
    (hbound : carry.val * 2^256 + v dividend < 2^(64*(j + m + 1))) :
    carry.val * 2^256 + v dividend = low dividend j + S * 2^(64*j) := by
  by_cases hjm4 : j + m = 4
  · have hhead' : head = carry.val := by rw [hhead, if_pos hjm4]
    have hlow4 : low dividend (j + m) = v dividend := by
      rw [hjm4]; exact low_four dividend
    have hscale : S * 2^(64*j) = carry.val * 2^256 + seglow * 2^(64*j) := by
      rw [hS, hhead', add_mul, mul_assoc]
      have hp : 2^(64*m) * 2^(64*j) = 2^256 := by
        rw [← pow_add]; congr 1; omega
      rw [hp]
    linarith only [hseglow, hlow4, hscale]
  · obtain ⟨s, hslt, hs⟩ := low_add_decomp dividend (j + m + 1)
      (4 - (j + m + 1))
    have hlow4 : low dividend 4 = v dividend := low_four dividend
    have he : j + m + 1 + (4 - (j + m + 1)) = 4 := by omega
    rw [he] at hs
    have hsucc : low dividend (j + m + 1)
        = low dividend (j + m)
          + w dividend (j + m) * 2^(64*(j + m)) := by
      rw [show j + m + 1 = (j + m) + 1 from rfl, low_succ]
    have hhead' : head = w dividend (j + m) := by rw [hhead, if_neg hjm4]
    set H : Nat := carry.val * 2^(256 - 64*(j + m + 1)) + s with hHdef
    have hNdec : carry.val * 2^256 + v dividend
        = low dividend j + S * 2^(64*j) + H * 2^(64*(j + m + 1)) := by
      have hp1 : 2^256
          = 2^(256 - 64*(j + m + 1)) * 2^(64*(j + m + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hscale1 : S * 2^(64*j)
          = seglow * 2^(64*j)
            + w dividend (j + m) * 2^(64*(j + m)) := by
        rw [hS, hhead', add_mul, mul_assoc]
        have hp : 2^(64*m) * 2^(64*j) = 2^(64*(j + m)) := by
          rw [← pow_add]; congr 1; ring
        rw [hp]
        ring
      have hscale2 : H * 2^(64*(j + m + 1))
          = carry.val * 2^256 + s * 2^(64*(j + m + 1)) := by
        rw [hHdef, hp1]
        ring
      linarith only [hseglow, hs, hsucc, hlow4, hscale1, hscale2]
    have hH0 : H = 0 := by
      by_contra hne
      have h1 : 2^(64*(j + m + 1)) ≤ H * 2^(64*(j + m + 1)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      linarith only [hNdec, hbound, h1,
        Nat.zero_le (low dividend j + S * 2^(64*j))]
    rw [hNdec, hH0]
    simp only [zero_mul, add_zero]

theorem div_loop_setup (j m : Std.Usize) (dividend divisor : U) (carry : Std.U64)
    (hm : 2 ≤ m.val) (hm4 : m.val ≤ 4) (hjm : j.val + m.val ≤ 4)
    (hdtop : 2^63 ≤ w divisor (m.val - 1))
    (hdabove : ∀ i, m.val ≤ i → i < 4 → w divisor i = 0)
    (hbound : carry.val * 2^256 + v dividend
      < v divisor * 2^(64*(j.val + 1))) :
    ∃ D S A T t head seglow lowS,
      D = v divisor ∧
      S = head * 2^(64*m.val) + seglow ∧
      A = w divisor (m.val-1) * 2^64 + w divisor (m.val-2) ∧
      T = (head * 2^64 + w dividend (j.val + m.val - 1)) * 2^64
        + w dividend (j.val + m.val - 2) ∧
      t = S / D ∧
      head = (if j.val + m.val = 4 then carry.val
        else w dividend (j.val + m.val)) ∧
      low divisor m.val = D ∧ D < 2^(64*m.val) ∧ 0 < D ∧
      head < 2^64 ∧
      low dividend (j.val + m.val)
        = low dividend j.val + seglow * 2^(64*j.val) ∧
      lowS < 2^(64*(m.val-2)) ∧
      S = T * 2^(64*(m.val-2)) + lowS ∧
      D = A * 2^(64*(m.val-2)) + low divisor (m.val-2) ∧
      carry.val * 2^256 + v dividend
        = low dividend j.val + S * 2^(64*j.val) ∧
      S < D * 2^64 ∧ head ≤ w divisor (m.val - 1) ∧
      t < 2^64 ∧ t * D ≤ S ∧ S < (t + 1) * D ∧ t * A ≤ T := by
  -- abbreviations and decompositions
  set D := v divisor with hDdef
  have hlowD : low divisor m.val = D :=
    low_eq_v_of_above_zero divisor m.val hm4 hdabove
  have hDlt : D < 2^(64*m.val) :=
    v_lt_pow_of_above_zero divisor m.val hm4 hdabove
  have hDge : 2^(64*(m.val-1)) ≤ D :=
    pow_le_v_of_word_ne divisor m.val (by omega) hm4 (by omega)
  have hDpos : 0 < D := by
    have : 0 < 2^(64*(m.val-1)) := by positivity
    omega
  set head : Nat := if j.val + m.val = 4 then carry.val
    else w dividend (j.val + m.val) with hheaddef
  have hheadlt : head < 2^64 := by
    rw [hheaddef]; split
    · exact u64_bound carry
    · exact w_bound _ _
  obtain ⟨seglow, hseglowlt, hseglow⟩ := low_add_decomp dividend j.val m.val
  obtain ⟨lowS, hlowSlt, hlowS⟩ := low_add_decomp dividend j.val (m.val - 2)
  have hjm2 : j.val + (m.val - 2) = j.val + m.val - 2 := by omega
  rw [hjm2] at hlowS
  set S : Nat := head * 2^(64*m.val) + seglow with hSdef
  set A : Nat := w divisor (m.val-1) * 2^64 + w divisor (m.val-2) with hAdef
  set T : Nat := (head * 2^64 + w dividend (j.val + m.val - 1)) * 2^64
    + w dividend (j.val + m.val - 2) with hTdef
  have hpowB : 2^(64*m.val) = 2^(64*(m.val-2)) * 2^128 := by
    rw [← pow_add]; congr 1; omega
  have hpowB1 : 2^(64*(m.val-1)) = 2^(64*(m.val-2)) * 2^64 := by
    rw [← pow_add]; congr 1; omega
  have hseglow_eq : seglow = lowS
      + w dividend (j.val + m.val - 2) * 2^(64*(m.val-2))
      + w dividend (j.val + m.val - 1) * 2^(64*(m.val-1)) := by
    have h1 : low dividend (j.val + m.val - 1)
        = low dividend (j.val + m.val - 2)
          + w dividend (j.val + m.val - 2) * 2^(64*(j.val + m.val - 2)) := by
      have he : j.val + m.val - 1 = (j.val + m.val - 2) + 1 := by omega
      rw [he, low_succ]
    have h2 : low dividend (j.val + m.val)
        = low dividend (j.val + m.val - 1)
          + w dividend (j.val + m.val - 1) * 2^(64*(j.val + m.val - 1)) := by
      have he : j.val + m.val = (j.val + m.val - 1) + 1 := by omega
      rw [he, low_succ]
      simp only [Nat.add_sub_cancel]
    have hp1 : 2^(64*(j.val + m.val - 2))
        = 2^(64*j.val) * 2^(64*(m.val-2)) := by
      rw [← pow_add]; congr 1; omega
    have hp2 : 2^(64*(j.val + m.val - 1))
        = 2^(64*j.val) * 2^(64*(m.val-1)) := by
      rw [← pow_add]; congr 1; omega
    have hpos : 0 < 2^(64*j.val) := by positivity
    have heq : (lowS + w dividend (j.val + m.val - 2) * 2^(64*(m.val-2))
        + w dividend (j.val + m.val - 1) * 2^(64*(m.val-1))) * 2^(64*j.val)
        = seglow * 2^(64*j.val) := by
      have hdist : (lowS + w dividend (j.val + m.val - 2) * 2^(64*(m.val-2))
          + w dividend (j.val + m.val - 1) * 2^(64*(m.val-1))) * 2^(64*j.val)
          = lowS * 2^(64*j.val)
            + w dividend (j.val + m.val - 2) * 2^(64*(j.val + m.val - 2))
            + w dividend (j.val + m.val - 1) * 2^(64*(j.val + m.val - 1)) := by
        rw [hp1, hp2]; ring
      omega
    exact Nat.mul_right_cancel hpos heq.symm
  have hS_eq : S = T * 2^(64*(m.val-2)) + lowS := by
    rw [hSdef, hTdef, hseglow_eq, hpowB, hpowB1]
    ring
  have hD_eq : D = A * 2^(64*(m.val-2)) + low divisor (m.val-2) := by
    have h1 : low divisor (m.val - 1)
        = low divisor (m.val - 2)
          + w divisor (m.val - 2) * 2^(64*(m.val - 2)) := by
      have he : m.val - 1 = (m.val - 2) + 1 := by omega
      rw [he, low_succ]
    have h2 : low divisor m.val
        = low divisor (m.val - 1)
          + w divisor (m.val - 1) * 2^(64*(m.val - 1)) := by
      have he : m.val = (m.val - 1) + 1 := by omega
      rw [he, low_succ]
      simp only [Nat.add_sub_cancel]
    rw [← hlowD, h2, h1, hAdef, hpowB1]
    ring
  -- N decomposition, high part vanishes by bound
  have hN : carry.val * 2^256 + v dividend
      = low dividend j.val + S * 2^(64*j.val) := by
    apply ext_eq_low_add_seg dividend carry j.val m.val head seglow S hjm
      rfl hSdef hseglow
    have h2 : D * 2^(64*(j.val + 1)) < 2^(64*(j.val + m.val + 1)) := by
      have hp : 2^(64*(j.val + m.val + 1))
          = 2^(64*m.val) * 2^(64*(j.val + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [hp]
      exact Nat.mul_lt_mul_of_pos_right hDlt (by positivity)
    linarith only [hbound, h2]
  have hSlt : S < D * 2^64 := by
    have h1 : S * 2^(64*j.val) < D * 2^(64*(j.val+1)) := by
      have hp : 2^(64*(j.val+1)) = 2^(64*j.val) * 2^64 := by rw [show 64*(j.val+1) = 64*j.val + 64 by ring, pow_add]
      have hDpow : D * 2^(64*(j.val+1)) = D * 2^64 * 2^(64*j.val) := by
        rw [hp]; ring
      linarith only [hN, hbound, hDpow, Nat.zero_le (low dividend j.val)]
    have hp : D * 2^(64*(j.val+1)) = (D * 2^64) * 2^(64*j.val) := by
      rw [show 64*(j.val+1) = 64*j.val + 64 by ring, pow_add]
      ring
    rw [hp] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  have hhead_le : head ≤ w divisor (m.val - 1) := by
    by_contra hgt
    push_neg at hgt
    have h1 : (w divisor (m.val-1) + 1) * 2^(64*m.val) ≤ S := by
      rw [hSdef]
      have hmul := Nat.mul_le_mul_right (2^(64*m.val)) hgt
      linarith only [hmul, Nat.zero_le seglow]
    have h2 : D < (w divisor (m.val-1) + 1) * 2^(64*(m.val-1)) := by
      rw [hD_eq, hAdef]
      have hlowlt := low_lt divisor (m.val-2)
      nlinarith [hlowlt, w_bound divisor (m.val-2), hpowB1]
    have h3 : D * 2^64 < (w divisor (m.val-1) + 1) * 2^(64*m.val) := by
      have hp : 2^(64*m.val) = 2^(64*(m.val-1)) * 2^64 := by
        rw [show 64*m.val = 64*(m.val-1) + 64 by omega, pow_add]
      have hmul := Nat.mul_lt_mul_of_pos_right h2 (show 0 < 2^64 by positivity)
      rw [hp, ← mul_assoc]
      exact hmul
    linarith only [hSlt, h1, h3]
  set t : Nat := S / D with htdef
  have htlt : t < 2^64 := by
    rw [htdef]
    apply Nat.div_lt_of_lt_mul
    exact hSlt
  have htD : t * D ≤ S := by
    rw [htdef, Nat.mul_comm]
    exact Nat.mul_div_le S D
  have hSlt_t : S < (t + 1) * D := by
    have hdm := Nat.div_add_mod S D
    have hmod : S % D < D := Nat.mod_lt S hDpos
    rw [← htdef] at hdm
    nlinarith [hdm, hmod]
  have htA : t * A ≤ T := by
    have hB : 0 < 2^(64*(m.val-2)) := by positivity
    have h1 : (t * A) * 2^(64*(m.val-2)) ≤ t * D := by
      rw [hD_eq]
      have hdist : t * (A * 2^(64*(m.val-2)) + low divisor (m.val-2))
          = (t * A) * 2^(64*(m.val-2)) + t * low divisor (m.val-2) := by ring
      omega
    have h2 : S < (T + 1) * 2^(64*(m.val-2)) := by
      rw [hS_eq]
      have hdist : (T + 1) * 2^(64*(m.val-2))
          = T * 2^(64*(m.val-2)) + 2^(64*(m.val-2)) := by ring
      omega
    by_contra hgt
    push_neg at hgt
    have h3 : (T + 1) * 2^(64*(m.val-2)) ≤ (t * A) * 2^(64*(m.val-2)) :=
      Nat.mul_le_mul_right _ hgt
    linarith only [h1, h2, h3, htD]
  exact ⟨D, S, A, T, t, head, seglow, lowS, hDdef, hSdef, hAdef, hTdef,
    htdef, hheaddef, hlowD, hDlt, hDpos, hheadlt, hseglow, hlowSlt,
    hS_eq, hD_eq, hN, hSlt, hhead_le, htlt, htD, hSlt_t, htA⟩

theorem div_loop_spec_of_setup (j m : Std.Usize)
    (dividend divisor quotient : U) (carry : Std.U64)
    (hm : 2 ≤ m.val) (hm4 : m.val ≤ 4) (hjm : j.val + m.val ≤ 4)
    (hdtop : 2^63 ≤ w divisor (m.val - 1))
    (hbound : carry.val * 2^256 + v dividend
      < v divisor * 2^(64*(j.val + 1)))
    (hquotword : w quotient j.val = 0)
    (D S A T t head seglow lowS : Nat)
    (hDdef : D = v divisor)
    (hSdef : S = head * 2^(64*m.val) + seglow)
    (hAdef : A = w divisor (m.val-1) * 2^64 + w divisor (m.val-2))
    (hTdef : T = (head * 2^64 + w dividend (j.val + m.val - 1)) * 2^64
      + w dividend (j.val + m.val - 2))
    (htdef : t = S / D)
    (hheaddef : head = (if j.val + m.val = 4 then carry.val
      else w dividend (j.val + m.val)))
    (hlowD : low divisor m.val = D) (hDlt : D < 2^(64*m.val))
    (hDpos : 0 < D) (hheadlt : head < 2^64)
    (hseglow : low dividend (j.val + m.val)
      = low dividend j.val + seglow * 2^(64*j.val))
    (hlowSlt : lowS < 2^(64*(m.val-2)))
    (hS_eq : S = T * 2^(64*(m.val-2)) + lowS)
    (hD_eq : D = A * 2^(64*(m.val-2)) + low divisor (m.val-2))
    (hN : carry.val * 2^256 + v dividend
      = low dividend j.val + S * 2^(64*j.val))
    (hSlt : S < D * 2^64) (hhead_le : head ≤ w divisor (m.val - 1))
    (htlt : t < 2^64) (htD : t * D ≤ S) (hSlt_t : S < (t + 1) * D)
    (htA : t * A ≤ T)
    (quotient' dividend' : U) (carry' : Std.U64)
    (h : div_loop j m dividend carry divisor quotient
      = ok ((quotient', dividend'), carry')) :
    ∃ digit, digit < 2^64 ∧
      v quotient' = v quotient + digit * 2^(64*j.val) ∧
      (carry'.val * 2^256 + v dividend')
          + digit * v divisor * 2^(64*j.val)
        = carry.val * 2^256 + v dividend ∧
      carry'.val * 2^256 + v dividend' < v divisor * 2^(64*j.val) ∧
      ∀ i, i ≠ j.val → i < 4 → w quotient' i = w quotient i := by
  obtain ⟨i, hi, hival⟩ := add_usize_ex j m (by simp; omega)
  have hiv : i.val = j.val + m.val := by simpa using hival
  obtain ⟨div_hi, hdiv_hi, hdiv_hival⟩ :
      ∃ z : Std.U64, (if i = NUM_WORDS then ok carry
          else U256Muldiv.get_word dividend i) = ok z ∧ z.val = head := by
    by_cases hjm4 : j.val + m.val = 4
    · refine ⟨carry, by simp [show i = NUM_WORDS from
        UScalar.eq_of_val_eq (by simp [hiv, hjm4, NUM_WORDS])], ?_⟩
      rw [hheaddef, if_pos hjm4]
    · obtain ⟨z, hz, hzval⟩ := get_word_eq dividend i (by omega)
      refine ⟨z, by simp [show i ≠ NUM_WORDS from fun hh => hjm4 (by
        have hv := congrArg UScalar.val hh; simp [hiv, NUM_WORDS] at hv; exact hv), hz], ?_⟩
      rw [hzval, hiv, hheaddef, if_neg hjm4]
  obtain ⟨i1, hi1, hi1val⟩ := sub_ex i 1#usize (by simp; omega)
  have hi1v : i1.val = j.val + m.val - 1 := by
    have : i1.val = i.val - 1 := by simpa using hi1val
    omega
  obtain ⟨i2, hi2, hi2val⟩ := get_word_eq dividend i1 (by omega)
  have hi2v : i2.val = w dividend (j.val + m.val - 1) := by rw [hi2val, hi1v]
  obtain ⟨d0, hd0, hd0val⟩ := hi_lo_eq div_hi i2
  have hd0v : d0.val = head * 2^64 + w dividend (j.val + m.val - 1) := by
    rw [hd0val, hdiv_hival, hi2v]
  obtain ⟨i3, hi3, hi3val⟩ := sub_ex m 1#usize (by simp; omega)
  have hi3v : i3.val = m.val - 1 := by simpa using hi3val
  obtain ⟨d1w, hd1w, hd1wval⟩ := get_word_u128_eq divisor i3 (by omega)
  have hd1wv : d1w.val = w divisor (m.val - 1) := by rw [hd1wval, hi3v]
  obtain ⟨q0, hq0eq, hq0val⟩ := div_u128_ex d0 d1w (by rw [hd1wv]; omega)
  have hq0v : q0.val = (head * 2^64 + w dividend (j.val + m.val - 1))
      / w divisor (m.val - 1) := by rw [hq0val, hd0v, hd1wv]
  obtain ⟨i4, hi4, hi4val⟩ := mul_u128_ex d1w q0 (by
    rw [hd1wv, hq0v]
    have hle : w divisor (m.val-1)
        * ((head * 2^64 + w dividend (j.val + m.val - 1))
          / w divisor (m.val - 1))
        ≤ head * 2^64 + w dividend (j.val + m.val - 1) :=
      Nat.mul_div_le _ _
    have hb1 := w_bound dividend (j.val + m.val - 1)
    omega)
  obtain ⟨rhat, hrhat, hrhatval⟩ := sub_ex d0 i4 (by
    rw [hi4val, hd1wv, hq0v, hd0v]
    exact Nat.mul_div_le _ _)
  have hrhatv : rhat.val = (head * 2^64 + w dividend (j.val + m.val - 1))
      - w divisor (m.val - 1) * q0.val := by
    rw [hrhatval, hi4val, hd1wv, hd0v]
  obtain ⟨i5, hi5, hi5val⟩ := sub_ex i 2#usize (by simp; omega)
  have hi5v : i5.val = j.val + m.val - 2 := by
    have : i5.val = i.val - 2 := by simpa using hi5val
    omega
  obtain ⟨d0_2, hd0_2, hd0_2val⟩ := get_word_eq dividend i5 (by omega)
  have hd0_2v : d0_2.val = w dividend (j.val + m.val - 2) := by
    rw [hd0_2val, hi5v]
  obtain ⟨i6, hi6, hi6val⟩ := sub_ex m 2#usize (by simp; omega)
  have hi6v : i6.val = m.val - 2 := by simpa using hi6val
  obtain ⟨d1_2w, hd1_2w, hd1_2wval⟩ := get_word_u128_eq divisor i6 (by omega)
  have hd1_2wv : d1_2w.val = w divisor (m.val - 2) := by rw [hd1_2wval, hi6v]
  obtain ⟨lorhat, hlorhat, hlorhatval⟩ := lo_eq rhat
  have hrhatlt : rhat.val < w divisor (m.val - 1) := by
    rw [hrhatv, hq0v]
    have hdm := Nat.div_add_mod
      (head * 2^64 + w dividend (j.val + m.val - 1)) (w divisor (m.val - 1))
    have hmod := Nat.mod_lt
      (head * 2^64 + w dividend (j.val + m.val - 1))
      (show 0 < w divisor (m.val - 1) by omega)
    have hle : w divisor (m.val - 1)
        * ((head * 2^64 + w dividend (j.val + m.val - 1))
          / w divisor (m.val - 1))
        ≤ head * 2^64 + w dividend (j.val + m.val - 1) :=
      Nat.mul_div_le _ _
    have hcomm : w divisor (m.val - 1)
        * ((head * 2^64 + w dividend (j.val + m.val - 1))
          / w divisor (m.val - 1))
        = ((head * 2^64 + w dividend (j.val + m.val - 1))
          / w divisor (m.val - 1)) * w divisor (m.val - 1) :=
      Nat.mul_comm _ _
    omega
  have hlorhatv : lorhat.val = rhat.val := by
    rw [hlorhatval, Nat.mod_eq_of_lt (by
      have hb := w_bound divisor (m.val - 1)
      omega)]
  obtain ⟨cmp1, hcmp1eq, hcmp1val⟩ := hi_lo_eq lorhat d0_2
  have hcmp1v : cmp1.val = rhat.val * 2^64 + w dividend (j.val + m.val - 2) := by
    rw [hcmp1val, hlorhatv, hd0_2v]
  obtain ⟨cmp2, hcmp2eq, hcmp2val⟩ :
      ∃ z : Std.U128, lift (core.num.U128.wrapping_mul q0 d1_2w) = ok z ∧
        z.val = (q0.val * w divisor (m.val - 2)) % 2^128 :=
    ⟨core.num.U128.wrapping_mul q0 d1_2w, by simp [lift], by
      rw [wrapping_mul_u128, hd1_2wv]⟩
  have hq0le : q0.val ≤ 2^64 + 1 := by
    by_contra hgt
    push_neg at hgt
    have hle : (2^64 + 2) * w divisor (m.val - 1)
        ≤ head * 2^64 + w dividend (j.val + m.val - 1) := by
      exact (Nat.le_div_iff_mul_le
        (show 0 < w divisor (m.val - 1) by omega)).mp
        (by rw [← hq0v]; omega)
    have hb := w_bound dividend (j.val + m.val - 1)
    have hheadscale : head * 2^64 ≤ w divisor (m.val - 1) * 2^64 :=
      Nat.mul_le_mul_right _ hhead_le
    have hle2 : (2^64 + 2) * w divisor (m.val - 1)
        = 2^64 * w divisor (m.val - 1) + 2 * w divisor (m.val - 1) := by ring
    have hcomm : 2^64 * w divisor (m.val - 1)
        = w divisor (m.val - 1) * 2^64 := Nat.mul_comm _ _
    linarith only [hle, hheadscale, hdtop, hb, hle2, hcomm]
  have htq0 : t ≤ q0.val := by
    rw [hq0v]
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have h1 : t * A ≤ T := htA
    rw [hAdef, hTdef] at h1
    have hscale : (t * w divisor (m.val - 1)) * 2^64 ≤ t * A := by
      rw [hAdef]
      have hdist : t * (w divisor (m.val - 1) * 2^64 + w divisor (m.val - 2))
          = (t * w divisor (m.val - 1)) * 2^64
            + t * w divisor (m.val - 2) := by ring
      linarith only [hdist, Nat.zero_le (t * w divisor (m.val - 2))]
    have hb := w_bound dividend (j.val + m.val - 2)
    have hAeq : t * A = (t * w divisor (m.val - 1)) * 2^64
        + t * w divisor (m.val - 2) := by rw [hAdef]; ring
    linarith only [h1, hscale, hb, hAeq]
  obtain ⟨qhat, hqhat_eq, htqhat, hqhatlt, hqhatA, rhat', hd0eq_rhat⟩ :
      ∃ qhat, div_loop_loop0 d1w q0 rhat d1_2w cmp1 cmp2 = ok qhat ∧
        t ≤ qhat.val ∧ qhat.val < 2^64 ∧ qhat.val * A ≤ T ∧
        ∃ rhat, (head * 2^64 + w dividend (j.val + m.val - 1))
          = d1w.val * qhat.val + rhat :=
    div_loop_loop0_spec d1w d1_2w q0 rhat cmp1 cmp2
      (head * 2^64 + w dividend (j.val + m.val - 1))
      (w dividend (j.val + m.val - 2)) t A T
      (by rw [hd1wv]; exact hdtop) (by rw [hd1wv]; exact w_bound _ _)
      (by rw [hd1_2wv]; exact w_bound _ _)
      (w_bound _ _) (by rw [hAdef, hd1wv, hd1_2wv]) hTdef
      (by rw [hq0v, hd1wv]) (by rw [hrhatv, hd1wv]) hcmp1v
      (by rw [hcmp2val, hd1_2wv]) hq0le htlt htq0
      (by rw [hd1wv]
          have hb := w_bound dividend (j.val + m.val - 1)
          have hscale : head * 2^64 ≤ w divisor (m.val - 1) * 2^64 :=
            Nat.mul_le_mul_right _ hhead_le
          linarith only [hscale, hb]) htA
  have hqhat_le : qhat.val ≤ t + 1 := by
    by_contra hgt
    push_neg at hgt
    have hqD : qhat.val * D ≤ S + D := by
      have hB : 0 < 2^(64*(m.val-2)) := by positivity
      have h1 : (qhat.val * A) * 2^(64*(m.val-2))
          ≤ T * 2^(64*(m.val-2)) :=
        Nat.mul_le_mul_right _ hqhatA
      have hlowDlt := low_lt divisor (m.val-2)
      have hAgt : qhat.val < A := by
        rw [hAdef]
        have hscale : 2^64 ≤ w divisor (m.val - 1) * 2^64 := by
          have h1 : 1 * 2^64 ≤ w divisor (m.val - 1) * 2^64 :=
            Nat.mul_le_mul_right _ (by omega)
          simpa using h1
        linarith only [hscale, hqhatlt, Nat.zero_le (w divisor (m.val-2))]
      have hqD_eq : qhat.val * D
          = (qhat.val * A) * 2^(64*(m.val-2))
            + qhat.val * low divisor (m.val-2) := by
        rw [hD_eq]; ring
      have hprod : qhat.val * low divisor (m.val-2)
          < A * 2^(64*(m.val-2)) :=
        Nat.mul_lt_mul_of_lt_of_le hAgt (Nat.le_of_lt hlowDlt) (by omega)
      have hSge : T * 2^(64*(m.val-2)) ≤ S := by
        rw [hS_eq]; exact Nat.le_add_right _ _
      have hDge : A * 2^(64*(m.val-2)) ≤ D := by
        rw [hD_eq]; exact Nat.le_add_right _ _
      linarith only [hqD_eq, h1, hprod, hSge, hDge]
    have hscale1 : (t + 2) * D ≤ qhat.val * D :=
      Nat.mul_le_mul_right D hgt
    have hscale2 : (t + 2) * D = (t + 1) * D + D := by ring
    linarith only [hqD, hSlt_t, hscale1, hscale2]
  obtain ⟨dividend1, k, hloop1_eq, hklt, heq1, hwords1⟩ :=
    div_loop_loop1_spec j m dividend divisor qhat hjm hqhatlt
  rw [hlowD] at heq1
  obtain ⟨d_head, hd_head, hd_headval⟩ :
      ∃ z : Std.U128, (if i = NUM_WORDS
          then ok (UScalar.cast .U128 carry)
          else do
            let i8 ← j + m
            U256Muldiv.get_word_u128 dividend1 i8) = ok z ∧ z.val = head := by
    by_cases hjm4 : j.val + m.val = 4
    · refine ⟨UScalar.cast .U128 carry, by simp [show i = NUM_WORDS from
        UScalar.eq_of_val_eq (by simp [hiv, hjm4, NUM_WORDS])], ?_⟩
      rw [cast_u64_u128, hheaddef, if_pos hjm4]
    · obtain ⟨i8, hi8, hi8val⟩ := add_usize_ex j m (by simp; omega)
      have hi8v : i8.val = j.val + m.val := by simpa using hi8val
      obtain ⟨z, hz, hzval⟩ := get_word_u128_eq dividend1 i8 (by omega)
      refine ⟨z, by simp [show i ≠ NUM_WORDS from fun hh => hjm4 (by
        have hv := congrArg UScalar.val hh; simp [hiv, NUM_WORDS] at hv; exact hv),
        hi8, hz], ?_⟩
      rw [hzval, hi8v, hwords1 (j.val + m.val) (Or.inr (le_refl _)) (by omega),
        hheaddef, if_neg hjm4]
  set t_wrap : Std.U128 := core.num.U128.wrapping_sub d_head k with ht_wrapdef
  have ht_wrapval : t_wrap.val = (head + 2^128 - k.val) % 2^128 := by
    rw [ht_wrapdef, wrapping_sub_u128, hd_headval]
  obtain ⟨dividend2, carry1, hdividend2_eq, hlow2, hword2head, hcarry1, hwords2⟩ :
      ∃ dividend2 carry1,
        (if i = NUM_WORDS then do
            let dividend_carry_space2 ←
              orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
                t_wrap
            ok (dividend1, dividend_carry_space2)
          else do
            let i8 ← j + m
            let i9 ←
              orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
                t_wrap
            let dividend3 ← U256Muldiv.update_word dividend1 i8 i9
            ok (dividend3, carry)) = ok (dividend2, carry1) ∧
        low dividend2 (j.val + m.val) = low dividend1 (j.val + m.val) ∧
        (j.val + m.val < 4 → w dividend2 (j.val + m.val)
          = (head + 2^64 - k.val) % 2^64) ∧
        carry1.val = (if j.val + m.val = 4 then (head + 2^64 - k.val) % 2^64
          else carry.val) ∧
        ∀ t, (t < j.val ∨ j.val + m.val < t) → t < 4 →
          w dividend2 t = w dividend t := by
    obtain ⟨lot, hlot, hlotval⟩ := lo_eq t_wrap
    have hlotv : lot.val = (head + 2^64 - k.val) % 2^64 := by
      rw [hlotval, ht_wrapval]
      have hk' : k.val < 2^64 := hklt
      omega
    by_cases hjm4 : j.val + m.val = 4
    · refine ⟨dividend1, lot, by simp [show i = NUM_WORDS from
          UScalar.eq_of_val_eq (by simp [hiv, hjm4, NUM_WORDS]), hlot],
        rfl, fun hh => by omega, by rw [if_pos hjm4, hlotv], ?_⟩
      intro t ht ht4
      exact hwords1 t (by omega) ht4
    · obtain ⟨i8, hi8, hi8val⟩ := add_usize_ex j m (by simp; omega)
      have hi8v : i8.val = j.val + m.val := by simpa using hi8val
      obtain ⟨dividend2, hupd, hupdw, -⟩ :=
        update_word_eq dividend1 i8 (by omega) lot
      refine ⟨dividend2, carry, by simp [show i ≠ NUM_WORDS from fun hh =>
          hjm4 (by simpa [hiv, NUM_WORDS] using congrArg UScalar.val hh),
          hi8, hlot, hupd], ?_, ?_, by rw [if_neg hjm4], ?_⟩
      · apply low_eq_of_words_eq
        intro t ht
        rw [hupdw t (by omega)]
        simp only [if_neg (show t ≠ i8.val by omega)]
      · intro _
        have := hupdw (j.val + m.val) (by omega)
        rwa [hi8v, if_pos rfl, hlotv] at this
      · intro t ht ht4
        rw [hupdw t ht4]
        simp only [if_neg (show t ≠ i8.val by omega)]
        exact hwords1 t (by omega) ht4
  set seglow1 : Nat := seg dividend1 j.val m.val with hseglow1def
  have hseglow1lt : seglow1 < 2^(64*m.val) := seg_lt _ _ _
  have hlow1j : low dividend1 j.val = low dividend j.val := by
    apply low_eq_of_words_eq
    intro t ht
    exact hwords1 t (Or.inl ht) (by omega)
  have hlow1decomp : low dividend1 (j.val + m.val)
      = low dividend j.val + seglow1 * 2^(64*j.val) := by
    have h := low_add_seg dividend1 j.val m.val
    rw [hlow1j] at h
    exact h
  have hseg_eq : seglow1 + qhat.val * D
      = seglow + k.val * 2^(64*m.val) := by
    have hpos : 0 < 2^(64*j.val) := by positivity
    have heq : (seglow1 + qhat.val * D) * 2^(64*j.val)
        = (seglow + k.val * 2^(64*m.val)) * 2^(64*j.val) := by
      have hp : 2^(64*(j.val + m.val))
          = 2^(64*m.val) * 2^(64*j.val) := by
        rw [← pow_add]; congr 1; ring
      have hscale : k.val * 2^(64*(j.val + m.val))
          = (k.val * 2^(64*m.val)) * 2^(64*j.val) := by
        rw [hp]; ring
      linarith only [heq1, hseglow, hlow1decomp, hscale]
    exact Nat.mul_right_cancel hpos heq
  set newhead : Nat := (head + 2^64 - k.val) % 2^64 with hnewheaddef
  set S2 : Nat := seglow1 + newhead * 2^(64*m.val) with hS2def
  have hExt2 : carry1.val * 2^256 + v dividend2
      = low dividend j.val + S2 * 2^(64*j.val) := by
    by_cases hjm4 : j.val + m.val = 4
    · have hcarry1' : carry1.val = newhead := by
        rw [hcarry1, if_pos hjm4]
      have hv2 : v dividend2 = low dividend1 (j.val + m.val) := by
        have h1 : low dividend2 (j.val + m.val) = v dividend2 := by
          rw [hjm4]; exact low_four dividend2
        omega
      have hscale : S2 * 2^(64*j.val)
          = seglow1 * 2^(64*j.val) + newhead * 2^256 := by
        rw [hS2def, add_mul, mul_assoc]
        have hp : 2^(64*m.val) * 2^(64*j.val) = 2^256 := by
          rw [← pow_add]; congr 1; omega
        rw [hp]
      linarith only [hlow1decomp, hv2, hscale, hcarry1']
    · have hcarry1' : carry1.val = carry.val := by rw [hcarry1, if_neg hjm4]
      have hv2 : v dividend2
          = low dividend2 (j.val + m.val)
            + newhead * 2^(64*(j.val + m.val))
            + seg dividend2 (j.val + m.val + 1) (4 - (j.val + m.val + 1))
              * 2^(64*(j.val + m.val + 1)) := by
        have h1 := low_add_seg dividend2 (j.val + m.val + 1)
          (4 - (j.val + m.val + 1))
        have he : j.val + m.val + 1 + (4 - (j.val + m.val + 1)) = 4 := by omega
        rw [he, low_four] at h1
        have hsucc : low dividend2 (j.val + m.val + 1)
            = low dividend2 (j.val + m.val)
              + w dividend2 (j.val + m.val) * 2^(64*(j.val + m.val)) := by
          rw [show j.val + m.val + 1 = (j.val + m.val) + 1 from rfl, low_succ]
        rw [hword2head (by omega)] at hsucc
        omega
      have hv : v dividend
          = low dividend (j.val + m.val)
            + head * 2^(64*(j.val + m.val))
            + seg dividend (j.val + m.val + 1) (4 - (j.val + m.val + 1))
              * 2^(64*(j.val + m.val + 1)) := by
        have h1 := low_add_seg dividend (j.val + m.val + 1)
          (4 - (j.val + m.val + 1))
        have he : j.val + m.val + 1 + (4 - (j.val + m.val + 1)) = 4 := by omega
        rw [he, low_four] at h1
        have hsucc : low dividend (j.val + m.val + 1)
            = low dividend (j.val + m.val)
              + w dividend (j.val + m.val) * 2^(64*(j.val + m.val)) := by
          rw [show j.val + m.val + 1 = (j.val + m.val) + 1 from rfl, low_succ]
        have hhead' : head = w dividend (j.val + m.val) := by
          rw [hheaddef, if_neg hjm4]
        rw [← hhead'] at hsucc
        omega
      have hseghigh : seg dividend2 (j.val + m.val + 1)
            (4 - (j.val + m.val + 1))
          = seg dividend (j.val + m.val + 1) (4 - (j.val + m.val + 1)) := by
        apply seg_eq_of_words_eq
        intro t ht1 ht2
        exact hwords2 t (Or.inr (by omega)) (by omega)
      have hscale : S2 * 2^(64*j.val)
          = seglow1 * 2^(64*j.val)
            + newhead * 2^(64*(j.val + m.val)) := by
        rw [hS2def]
        have hp : 2^(64*m.val) * 2^(64*j.val)
            = 2^(64*(j.val + m.val)) := by
          rw [← pow_add]; congr 1; ring
        rw [add_mul, mul_assoc, hp]
      have hscaleS : S * 2^(64*j.val)
          = seglow * 2^(64*j.val)
            + head * 2^(64*(j.val + m.val)) := by
        rw [hSdef]
        have hp : 2^(64*m.val) * 2^(64*j.val)
            = 2^(64*(j.val + m.val)) := by
          rw [← pow_add]; congr 1; ring
        rw [add_mul, mul_assoc, hp]; ring
      have hseghigh' : seg dividend2 (j.val + m.val + 1)
            (4 - (j.val + m.val + 1)) * 2^(64*(j.val + m.val + 1))
          = seg dividend (j.val + m.val + 1) (4 - (j.val + m.val + 1))
            * 2^(64*(j.val + m.val + 1)) := by rw [hseghigh]
      linarith only [hN, hv, hv2, hseghigh', hscale, hscaleS, hseglow,
        hlow1decomp, hlow2, hcarry1']
  have hdividend2_eq2 := hdividend2_eq
  simp only [hi, Aeneas.Std.bind_ok] at hdividend2_eq2
  have hd_head2 := hd_head
  simp only [hi, Aeneas.Std.bind_ok] at hd_head2
  have hcmp2eq2 : core.num.U128.wrapping_mul q0 d1_2w = cmp2 := by
    have h := hcmp2eq
    simp only [lift, Aeneas.Std.bind_ok] at h
    exact Result.ok_injective h
  have hqhat_eq2 := hqhat_eq
  rw [← hcmp2eq2] at hqhat_eq2
  have htransfer : ∀ (quotient_c dividend_c : U) (carry_c : Std.U64) (digit : Nat),
      div_loop j m dividend carry divisor quotient
        = ok ((quotient_c, dividend_c), carry_c) →
      digit < 2^64 →
      v quotient_c = v quotient + digit * 2^(64*j.val) →
      (carry_c.val * 2^256 + v dividend_c)
          + digit * v divisor * 2^(64*j.val)
        = carry.val * 2^256 + v dividend →
      carry_c.val * 2^256 + v dividend_c < v divisor * 2^(64*j.val) →
      (∀ i, i ≠ j.val → i < 4 → w quotient_c i = w quotient i) →
      ∃ digit, digit < 2^64 ∧
        v quotient' = v quotient + digit * 2^(64*j.val) ∧
        (carry'.val * 2^256 + v dividend')
            + digit * v divisor * 2^(64*j.val)
          = carry.val * 2^256 + v dividend ∧
        carry'.val * 2^256 + v dividend' < v divisor * 2^(64*j.val) ∧
        ∀ i, i ≠ j.val → i < 4 → w quotient' i = w quotient i := by
    intro quotient_c dividend_c carry_c digit hdiv hd1 hd2 hd3 hd4 hd5
    rw [h] at hdiv
    have heq := Result.ok_injective hdiv
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
    exact ⟨digit, hd1, hd2, hd3, hd4, hd5⟩
  by_cases hk_le : k.val ≤ head
  · have hnewhead : newhead = head - k.val := by
      rw [hnewheaddef]; omega
    have hS2eq : S2 + qhat.val * D = S := by
      rw [hS2def, hSdef, hnewhead]
      have hscale : (head - k.val) * 2^(64*m.val)
          = head * 2^(64*m.val) - k.val * 2^(64*m.val) :=
        Nat.sub_mul head k.val _
      have hscale2 : k.val * 2^(64*m.val) ≤ head * 2^(64*m.val) :=
        Nat.mul_le_mul_right _ hk_le
      calc seglow1 + (head - k.val) * 2^(64*m.val) + qhat.val * D
          = (seglow1 + qhat.val * D) + (head - k.val) * 2^(64*m.val) := by
            ring
        _ = (seglow + k.val * 2^(64*m.val))
            + (head * 2^(64*m.val) - k.val * 2^(64*m.val)) := by
            rw [hseg_eq, hscale]
        _ = head * 2^(64*m.val) + seglow := by omega
    obtain ⟨loq, hloq, hloqval⟩ := lo_eq qhat
    have hloqv : loq.val = qhat.val := by
      rw [hloqval, Nat.mod_eq_of_lt hqhatlt]
    obtain ⟨quotient_c, hquotient_c, hquotient_cw, hquotient_cv⟩ :=
      update_word_eq quotient j (by omega) loq
    have hvquotient_c : v quotient_c
        = v quotient + qhat.val * 2^(64*j.val) := by
      rw [hloqv, hquotword] at hquotient_cv
      omega
    have hS2lt : S2 < D := by
      linarith only [hS2eq, htqhat, htD, hSlt_t, hDpos, Nat.mul_le_mul_right D htqhat]
    apply htransfer quotient_c dividend2 carry1 qhat.val _ hqhatlt
      hvquotient_c _ _ _
    · unfold div_loop
      simp [hi, hdiv_hi, hi1, hi2, hd0, hi3, hd1w, hq0eq, hi4, hrhat,
        hi5, hd0_2, hi6, hd1_2w, hlorhat, hcmp1eq, hqhat_eq2,
        hloop1_eq, hd_head2, ← ht_wrapdef, hdividend2_eq2, lift,
        show ¬ d_head.val < k.val from by rw [hd_headval]; omega,
        hloq, hquotient_c]
    · have hscale : (S2 + qhat.val * D) * 2^(64*j.val)
          = S * 2^(64*j.val) := by rw [hS2eq]
      have hDv : D = v divisor := hDdef
      have hscale2 : qhat.val * v divisor * 2^(64*j.val)
          = (qhat.val * D) * 2^(64*j.val) := by rw [hDv]
      linarith only [hExt2, hN, hscale, hscale2]
    · have hlowlt := low_lt dividend j.val
      have hscale : S2 * 2^(64*j.val) ≤ (D - 1) * 2^(64*j.val) :=
        Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hS2lt)
      have hscale2 : (D - 1) * 2^(64*j.val)
          = D * 2^(64*j.val) - 2^(64*j.val) := by
        rw [Nat.sub_mul, Nat.one_mul]
      have hDv : D = v divisor := hDdef
      have hscale3 : v divisor * 2^(64*j.val) = D * 2^(64*j.val) := by
        rw [hDv]
      rw [hExt2, hscale3]
      calc low dividend j.val + S2 * 2^(64*j.val)
          < 2^(64*j.val) + (D - 1) * 2^(64*j.val) :=
            Nat.add_lt_add_of_lt_of_le hlowlt hscale
        _ = D * 2^(64*j.val) := by
            rw [hscale2, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hDpos)]
    · intro t ht ht4
      rw [hquotient_cw t ht4]
      simp only [if_neg ht]
  · push_neg at hk_le
    have hqhat_eq_t1 : qhat.val = t + 1 := by
      by_contra hne
      have hqhat_eq_t : qhat.val = t := by omega
      have hscaleq : qhat.val * D = t * D := by rw [hqhat_eq_t]
      have hscalek : (head + 1) * 2^(64*m.val) ≤ k.val * 2^(64*m.val) :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk_le)
      have hscaleh : (head + 1) * 2^(64*m.val)
          = head * 2^(64*m.val) + 2^(64*m.val) := by ring
      omega
    have hk_eq : k.val = head + 1 := by
      have h1 : k.val ≤ head + 1 := by
        by_contra hgt
        push_neg at hgt
        have hscaleq : qhat.val * D = (t + 1) * D := by rw [hqhat_eq_t1]
        have hscalek : (head + 2) * 2^(64*m.val)
            ≤ k.val * 2^(64*m.val) :=
          Nat.mul_le_mul_right _ hgt
        have hscaleh : (head + 2) * 2^(64*m.val)
            = head * 2^(64*m.val) + 2 * 2^(64*m.val) := by ring
        have hscalet : (t + 1) * D = t * D + D := by ring
        linarith only [hseg_eq, hSdef, hscaleq, hSlt_t, hseglow1lt,
          hDlt, hscalek, hscaleh, htD, hscalet]
      omega
    have hnewhead : newhead = 2^64 - 1 := by
      rw [hnewheaddef, hk_eq]
      omega
    obtain ⟨dividend3, k1, hloop2_eq, hk1le, heq2, hwords3⟩ :=
      div_loop_loop2_spec j m dividend2 divisor t_wrap hjm
    rw [hlowD] at heq2
    set seglow3 : Nat := seg dividend3 j.val m.val with hseglow3def
    have hseglow3lt : seglow3 < 2^(64*m.val) := seg_lt _ _ _
    have hlow3j : low dividend3 j.val = low dividend j.val := by
      apply low_eq_of_words_eq
      intro t ht
      rw [hwords3 t (Or.inl ht) (by omega)]
      exact hwords2 t (Or.inl ht) (by omega)
    have hlow3decomp : low dividend3 (j.val + m.val)
        = low dividend j.val + seglow3 * 2^(64*j.val) := by
      have h := low_add_seg dividend3 j.val m.val
      rw [hlow3j] at h
      exact h
    have hseg3_eq : seglow3 + k1.val * 2^(64*m.val)
        = seglow1 + D := by
      have hpos : 0 < 2^(64*j.val) := by positivity
      have heq : (seglow3 + k1.val * 2^(64*m.val)) * 2^(64*j.val)
          = (seglow1 + D) * 2^(64*j.val) := by
        have hp : 2^(64*(j.val + m.val))
            = 2^(64*m.val) * 2^(64*j.val) := by
          rw [← pow_add]; congr 1; ring
        have hscale : k1.val * 2^(64*(j.val + m.val))
            = (k1.val * 2^(64*m.val)) * 2^(64*j.val) := by
          rw [hp]; ring
        linarith only [heq2, hlow2, hlow1decomp, hlow3decomp, hscale]
      exact Nat.mul_right_cancel hpos heq
    have hk1_eq : k1.val = 1 := by
      by_contra hne
      have hk10 : k1.val = 0 := by omega
      rw [hk10] at hseg3_eq
      simp only [Nat.zero_mul, Nat.add_zero] at hseg3_eq
      have hscaleq : qhat.val * D = (t + 1) * D := by rw [hqhat_eq_t1]
      have hscalek : k.val * 2^(64*m.val)
          = head * 2^(64*m.val) + 2^(64*m.val) := by
        rw [hk_eq]; ring
      have hscalet : (t + 1) * D = t * D + D := by ring
      linarith only [hseg3_eq, hseg_eq, hSdef, hscaleq, hscalek,
        hscalet, htD, hseglow3lt]
    have hseglow3_eq : seglow3 = S - t * D := by
      have hscaleq : qhat.val * D = (t + 1) * D := by rw [hqhat_eq_t1]
      have hscalek : k.val * 2^(64*m.val)
          = head * 2^(64*m.val) + 2^(64*m.val) := by
        rw [hk_eq]; ring
      have hscalet : (t + 1) * D = t * D + D := by ring
      rw [hk1_eq] at hseg3_eq
      simp only [Nat.one_mul] at hseg3_eq
      omega
    by_cases hjm4 : j.val + m.val = 4
    · exfalso
      obtain ⟨i8, hi8, hi8val⟩ := add_usize_ex j m (by simp; omega)
      have hi8v : i8.val = j.val + m.val := by simpa using hi8val
      have hfail : ∃ err, U256Muldiv.get_word_u128 dividend3 i8 = fail err := by
        simp [U256Muldiv.get_word_u128, U256Muldiv.get_word,
          Array.index_usize, hi8v, hjm4,
          show dividend3.items.val.length = 4 from by
            have := dividend3.items.property; simp at this ⊢]
      obtain ⟨err, herr⟩ := hfail
      have hi8i : i8 = i := UScalar.eq_of_val_eq (by simp [hi8v, hiv])
      rw [hi8i] at herr
      obtain ⟨qhat2, hqhat2, -⟩ := sub_ex qhat 1#u128 (by simp; omega)
      unfold div_loop at h
      simp [hi, hdiv_hi, hi1, hi2, hd0, hi3, hd1w, hq0eq, hi4, hrhat,
        hi5, hd0_2, hi6, hd1_2w, hlorhat, hcmp1eq, hqhat_eq2,
        hloop1_eq, hd_head2, ← ht_wrapdef, hdividend2_eq2, lift,
        show d_head.val < k.val from by rw [hd_headval]; exact hk_le,
        hloop2_eq, hi8, herr, hqhat2] at h
    · obtain ⟨i8, hi8, hi8val⟩ := add_usize_ex j m (by simp; omega)
      have hi8v : i8.val = j.val + m.val := by simpa using hi8val
      obtain ⟨i9, hi9, hi9val⟩ := get_word_u128_eq dividend3 i8 (by omega)
      have hi9v : i9.val = newhead := by
        rw [hi9val, hi8v, hwords3 (j.val + m.val) (Or.inr (le_refl _))
          (by omega), hword2head (by omega)]
      obtain ⟨i10, hi10, hi10val⟩ :
          ∃ z : Std.U128, lift (core.num.U128.wrapping_add i9 k1) = ok z ∧
            z.val = (newhead + 1) % 2^128 :=
        ⟨core.num.U128.wrapping_add i9 k1, by simp [lift], by
          rw [wrapping_add_u128, hi9v, hk1_eq]⟩
      obtain ⟨new_carry, hnew_carry, hnew_carryval⟩ := lo_eq i10
      have hnew_carryv : new_carry.val = 0 := by
        rw [hnew_carryval, hi10val, hnewhead]
        omega
      obtain ⟨i11, hi11, hi11val⟩ := get_word_u128_eq dividend3 i8 (by omega)
      have hi11v : i11.val = newhead := by
        rw [hi11val, hi8v, hwords3 (j.val + m.val) (Or.inr (le_refl _))
          (by omega), hword2head (by omega)]
      obtain ⟨i12, hi12, hi12val⟩ :
          ∃ z : Std.U128, lift (core.num.U128.wrapping_add i11 k1) = ok z ∧
            z.val = (newhead + 1) % 2^128 :=
        ⟨core.num.U128.wrapping_add i11 k1, by simp [lift], by
          rw [wrapping_add_u128, hi11v, hk1_eq]⟩
      obtain ⟨i13, hi13, hi13val⟩ := lo_eq i12
      have hi13v : i13.val = 0 := by
        rw [hi13val, hi12val, hnewhead]
        omega
      obtain ⟨dividend4, hdividend4, hdividend4w, -⟩ :=
        update_word_eq dividend3 i8 (by omega) i13
      have hExt4 : carry1.val * 2^256 + v dividend4
          = low dividend j.val + seglow3 * 2^(64*j.val) := by
        have hcarry1' : carry1.val = carry.val := by
          rw [hcarry1, if_neg hjm4]
        have hv4 : v dividend4
            = low dividend4 (j.val + m.val)
              + seg dividend4 (j.val + m.val + 1) (4 - (j.val + m.val + 1))
                * 2^(64*(j.val + m.val + 1)) := by
          have h1 := low_add_seg dividend4 (j.val + m.val + 1)
            (4 - (j.val + m.val + 1))
          have he : j.val + m.val + 1 + (4 - (j.val + m.val + 1)) = 4 := by
            omega
          rw [he, low_four] at h1
          have hsucc : low dividend4 (j.val + m.val + 1)
              = low dividend4 (j.val + m.val)
                + w dividend4 (j.val + m.val) * 2^(64*(j.val + m.val)) := by
            rw [show j.val + m.val + 1 = (j.val + m.val) + 1 from rfl,
              low_succ]
          have hw4 : w dividend4 (j.val + m.val) = 0 := by
            have := hdividend4w (j.val + m.val) (by omega)
            rwa [hi8v, if_pos rfl, hi13v] at this
          rw [hw4] at hsucc
          simp only [Nat.zero_mul, Nat.add_zero] at hsucc
          omega
        have hv : v dividend
            = low dividend (j.val + m.val)
              + head * 2^(64*(j.val + m.val))
              + seg dividend (j.val + m.val + 1) (4 - (j.val + m.val + 1))
                * 2^(64*(j.val + m.val + 1)) := by
          have h1 := low_add_seg dividend (j.val + m.val + 1)
            (4 - (j.val + m.val + 1))
          have he : j.val + m.val + 1 + (4 - (j.val + m.val + 1)) = 4 := by
            omega
          rw [he, low_four] at h1
          have hsucc : low dividend (j.val + m.val + 1)
              = low dividend (j.val + m.val)
                + w dividend (j.val + m.val) * 2^(64*(j.val + m.val)) := by
            rw [show j.val + m.val + 1 = (j.val + m.val) + 1 from rfl,
              low_succ]
          have hhead' : head = w dividend (j.val + m.val) := by
            rw [hheaddef, if_neg hjm4]
          rw [← hhead'] at hsucc
          omega
        have hseghigh : seg dividend4 (j.val + m.val + 1)
              (4 - (j.val + m.val + 1))
            = seg dividend (j.val + m.val + 1) (4 - (j.val + m.val + 1)) := by
          apply seg_eq_of_words_eq
          intro t ht1 ht2
          rw [hdividend4w t (by omega)]
          simp only [if_neg (show t ≠ i8.val by omega)]
          rw [hwords3 t (Or.inr (by omega)) (by omega)]
          exact hwords2 t (Or.inr (by omega)) (by omega)
        have hlow4 : low dividend4 (j.val + m.val)
            = low dividend3 (j.val + m.val) := by
          apply low_eq_of_words_eq
          intro t ht
          rw [hdividend4w t (by omega)]
          simp only [if_neg (show t ≠ i8.val by omega)]
        have hscaleS : S * 2^(64*j.val)
            = seglow * 2^(64*j.val)
              + head * 2^(64*(j.val + m.val)) := by
          rw [hSdef]
          have hp : 2^(64*m.val) * 2^(64*j.val)
              = 2^(64*(j.val + m.val)) := by
            rw [← pow_add]; congr 1; ring
          rw [add_mul, mul_assoc, hp]; ring
        have hseghigh' : seg dividend4 (j.val + m.val + 1)
              (4 - (j.val + m.val + 1)) * 2^(64*(j.val + m.val + 1))
            = seg dividend (j.val + m.val + 1) (4 - (j.val + m.val + 1))
              * 2^(64*(j.val + m.val + 1)) := by rw [hseghigh]
        linarith only [hN, hv, hv4, hseghigh', hscaleS, hseglow,
          hlow3decomp, hlow4, hcarry1']
      obtain ⟨qhat2, hqhat2, hqhat2val⟩ := sub_ex qhat 1#u128 (by simp; omega)
      have hqhat2v : qhat2.val = t := by
        have : qhat2.val = qhat.val - 1 := by simpa using hqhat2val
        omega
      obtain ⟨loq, hloq, hloqval⟩ := lo_eq qhat2
      have hloqv : loq.val = t := by
        rw [hloqval, hqhat2v, Nat.mod_eq_of_lt htlt]
      obtain ⟨quotient_c, hquotient_c, hquotient_cw, hquotient_cv⟩ :=
        update_word_eq quotient j (by omega) loq
      have hvquotient_c : v quotient_c
          = v quotient + t * 2^(64*j.val) := by
        rw [hloqv, hquotword] at hquotient_cv
        omega
      apply htransfer quotient_c dividend4 carry1 t _ htlt
        hvquotient_c _ _ _
      · unfold div_loop
        simp only [hi, hdiv_hi, hi1, hi2, hd0, hi3, hd1w, hq0eq, hi4, hrhat,
          hi5, hd0_2, hi6, hd1_2w, hlorhat, hcmp1eq, hqhat_eq2,
          hloop1_eq, hd_head2, ← ht_wrapdef, hdividend2_eq2, lift,
          show d_head.val < k.val from by rw [hd_headval]; exact hk_le,
          show k > d_head from show d_head.val < k.val from by
            rw [hd_headval]; exact hk_le,
          hloop2_eq, Aeneas.Std.bind_ok, if_true]
        have hi8i : i8 = i := UScalar.eq_of_val_eq (by simp [hi8v, hiv])
        rw [hi8i] at hi9 hi11 hdividend4
        have hnotNUM : ¬ i = NUM_WORDS := fun hh => hjm4 (by
          have hv := congrArg UScalar.val hh
          simp [hiv, NUM_WORDS] at hv; exact hv)
        have hd_head3 := hd_head2
        rw [if_neg hnotNUM] at hd_head3
        have hdividend2_eq3 := hdividend2_eq2
        rw [if_neg hnotNUM] at hdividend2_eq3
        obtain ⟨lot, hlot, -⟩ := lo_eq t_wrap
        have hupd : U256Muldiv.update_word dividend1 i lot = ok dividend2 := by
          have h := hdividend2_eq3
          simp only [hlot, Aeneas.Std.bind_ok] at h
          obtain ⟨d2', hd2', hpair⟩ := bind_ok_inv h
          obtain ⟨rfl, -⟩ := Result.ok_injective hpair
          exact hd2'
        have hcarry1' : carry1 = carry := by
          have h := hcarry1
          rw [if_neg hjm4] at h
          exact UScalar.eq_of_val_eq h
        have hi10' : core.num.U128.wrapping_add i9 k1 = i10 := by
          have h := hi10
          simp only [lift, Aeneas.Std.bind_ok] at h
          exact Result.ok_injective h
        have hi12' : core.num.U128.wrapping_add i11 k1 = i12 := by
          have h := hi12
          simp only [lift, Aeneas.Std.bind_ok] at h
          exact Result.ok_injective h
        have hnc : new_carry = i13 := by
          have hi9i11 : i9 = i11 :=
            UScalar.eq_of_val_eq (by rw [hi9v, hi11v])
          have hi10i12 : i10 = i12 := by
            rw [← hi10', ← hi12', hi9i11]
          rw [hi10i12] at hnew_carry
          exact Result.ok_injective (hnew_carry.symm.trans hi13)
        simp [hi9, hi10', hnew_carry, if_false, hlot, hupd, hcarry1', hnc,
          show d_head.val < k.val from by rw [hd_headval]; exact hk_le,
          show ¬ i = NUM_WORDS from fun hh => hjm4 (by
            have hv := congrArg UScalar.val hh
            simp [hiv, NUM_WORDS] at hv; exact hv),
          hi11, hi12', hi13, hdividend4, hqhat2, hloq, hquotient_c,
          hd_head3, hdividend2_eq3, hloop2_eq, ← ht_wrapdef, lift,
          Aeneas.Std.bind_ok, if_true]
      · have hscale : (seglow3 + t * D) * 2^(64*j.val)
            = S * 2^(64*j.val) := by
          have h1 : seglow3 + t * D = S := by omega
          rw [h1]
        have hDv : D = v divisor := hDdef
        have hscale2 : t * v divisor * 2^(64*j.val)
            = (t * D) * 2^(64*j.val) := by rw [hDv]
        linarith only [hExt4, hN, hscale, hscale2]
      · have hlowlt := low_lt dividend j.val
        have hseglt : seglow3 < D := by
          have hscalet : (t + 1) * D = t * D + D := by ring
          omega
        have hscale : seglow3 * 2^(64*j.val)
            ≤ (D - 1) * 2^(64*j.val) :=
          Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hseglt)
        have hscale2 : (D - 1) * 2^(64*j.val)
            = D * 2^(64*j.val) - 2^(64*j.val) := by
          rw [Nat.sub_mul, Nat.one_mul]
        have hDv : D = v divisor := hDdef
        have hscale3 : v divisor * 2^(64*j.val) = D * 2^(64*j.val) := by
          rw [hDv]
        rw [hExt4, hscale3]
        calc low dividend j.val + seglow3 * 2^(64*j.val)
            < 2^(64*j.val) + (D - 1) * 2^(64*j.val) :=
              Nat.add_lt_add_of_lt_of_le hlowlt hscale
          _ = D * 2^(64*j.val) := by
              rw [hscale2, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left _ hDpos)]
      · intro t ht ht4
        rw [hquotient_cw t ht4]
        simp only [if_neg ht]


theorem div_loop_spec (j m : Std.Usize) (dividend divisor quotient : U) (carry : Std.U64)
    (hm : 2 ≤ m.val) (hm4 : m.val ≤ 4) (hjm : j.val + m.val ≤ 4)
    (hdtop : 2^63 ≤ w divisor (m.val - 1))
    (hdabove : ∀ i, m.val ≤ i → i < 4 → w divisor i = 0)
    (hbound : carry.val * 2^256 + v dividend
      < v divisor * 2^(64*(j.val + 1)))
    (hquotword : w quotient j.val = 0)
    (quotient' dividend' : U) (carry' : Std.U64)
    (h : div_loop j m dividend carry divisor quotient
      = ok ((quotient', dividend'), carry')) :
    ∃ digit, digit < 2^64 ∧
      v quotient' = v quotient + digit * 2^(64*j.val) ∧
      (carry'.val * 2^256 + v dividend')
          + digit * v divisor * 2^(64*j.val)
        = carry.val * 2^256 + v dividend ∧
      carry'.val * 2^256 + v dividend' < v divisor * 2^(64*j.val) ∧
      ∀ i, i ≠ j.val → i < 4 → w quotient' i = w quotient i := by
  obtain ⟨D, S, A, T, t, head, seglow, lowS, hDdef, hSdef, hAdef, hTdef,
    htdef, hheaddef, hlowD, hDlt, hDpos, hheadlt, hseglow, hlowSlt,
    hS_eq, hD_eq, hN, hSlt, hhead_le, htlt, htD, hSlt_t, htA⟩ :=
    div_loop_setup j m dividend divisor carry hm hm4 hjm hdtop hdabove hbound
  exact div_loop_spec_of_setup j m dividend divisor quotient carry hm hm4 hjm
    hdtop hbound hquotword D S A T t head seglow lowS hDdef hSdef hAdef
    hTdef htdef hheaddef hlowD hDlt hDpos hheadlt hseglow hlowSlt hS_eq
    hD_eq hN hSlt hhead_le htlt htD hSlt_t htA quotient' dividend' carry' h

theorem div_loop1_spec (divisor : U) (m e0 : Std.Usize)
    (dividend0 quotient0 : U) (carry0 : Std.U64)
    (hm : 2 ≤ m.val) (hm4 : m.val ≤ 4) (he0m : e0.val + m.val ≤ 5)
    (hdtop : 2^63 ≤ w divisor (m.val - 1))
    (hdabove : ∀ i, m.val ≤ i → i < 4 → w divisor i = 0)
    (hq0v : v quotient0 = 0)
    (hq0w : ∀ i, i < e0.val → w quotient0 i = 0)
    (hbound0 : carry0.val * 2^256 + v dividend0
      < v divisor * 2^(64*e0.val))
    (df qf : U)
    (h : U256Muldiv.div_loop1 ⟨⟨0#usize, e0⟩⟩ divisor
        dividend0 quotient0 m carry0 = ok (df, qf)) :
    carry0.val * 2^256 + v dividend0 = v qf * v divisor + v df ∧
    v df < v divisor := by
  set D := v divisor with hDdef
  set N0 := carry0.val * 2^256 + v dividend0 with hN0def
  have hpost := loop_ok
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)
        × U × U × Std.U64 =>
      U256Muldiv.div_loop1.body divisor m st.1 st.2.1 st.2.2.1 st.2.2.2)
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)
        × U × U × Std.U64 =>
      ∃ e : Std.Usize, st.1 = ⟨⟨0#usize, e⟩⟩ ∧
        e.val + m.val ≤ 5 ∧
        N0 = v st.2.2.1 * D + (st.2.2.2.val * 2^256 + v st.2.1) ∧
        st.2.2.2.val * 2^256 + v st.2.1 < D * 2^(64*e.val) ∧
        ∀ i, i < e.val → w st.2.2.1 i = 0)
    (fun y : U × U => N0 = v y.2 * D + v y.1 ∧ v y.1 < D)
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)
        × U × U × Std.U64 => st.1.iter.end.val)
    (by
      intro st hinv r hr
      obtain ⟨iter, divd, quot, carry⟩ := st
      obtain ⟨e, hiter, hem, hN, hbound, hqw⟩ := hinv
      by_cases he0 : e.val = 0
      · have hnext := rev_next_none 0#usize e (by simp; omega)
        rw [hiter] at hr
        unfold U256Muldiv.div_loop1.body at hr
        simp only [hnext, Aeneas.Std.bind_ok] at hr
        have hr' : r = ControlFlow.done (divd, quot) :=
          (Result.ok_injective hr).symm
        subst hr'
        refine ⟨?_, ?_⟩
        · have hDle : D ≤ 2^256 := le_of_lt (v_bound divisor)
          have hb := hbound
          rw [he0] at hb
          simp at hb
          have hcarry0 : carry.val = 0 := by
            have h1 : carry.val * 2^256 < 1 * 2^256 :=
              lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_lt_of_le hb hDle)
            have h2 : carry.val < 1 :=
              Nat.lt_of_mul_lt_mul_right h1
            omega
          rw [hcarry0] at hN
          simpa using hN
        · have hDle : D ≤ 2^256 := le_of_lt (v_bound divisor)
          have hb := hbound
          rw [he0] at hb
          simp at hb
          have hcarry0 : carry.val = 0 := by
            have h1 : carry.val * 2^256 < 1 * 2^256 :=
              lt_of_le_of_lt (Nat.le_add_right _ _) (lt_of_lt_of_le hb hDle)
            have h2 : carry.val < 1 :=
              Nat.lt_of_mul_lt_mul_right h1
            omega
          rw [hcarry0] at hb
          simpa using hb
      · obtain ⟨e', he'v, hnext⟩ := rev_next 0#usize e (by simp; omega)
        rw [hiter] at hr
        unfold U256Muldiv.div_loop1.body at hr
        simp only [hnext, Aeneas.Std.bind_ok] at hr
        obtain ⟨⟨⟨q', d'⟩, c'⟩, hstep, hr'⟩ := bind_ok_inv hr
        have hr'' : r = ControlFlow.cont
            (⟨⟨0#usize, e'⟩⟩, d', q', c') :=
          (Result.ok_injective hr').symm
        subst hr''
        obtain ⟨digit, hdigit, hqv, hNeq, hbound', hqw'⟩ :=
          div_loop_spec e' m divd divisor quot carry hm hm4
            (by omega) hdtop hdabove
            (by
              have h1 : e'.val + 1 = e.val := by omega
              rw [h1]
              exact hbound)
            (hqw e'.val (by omega)) q' d' c' hstep
        refine ⟨⟨e', rfl, (by omega), ?_, hbound', ?_⟩, ?_⟩
        · rw [hqv]
          have hscale : (v quot + digit * 2^(64*e'.val)) * D
              = v quot * D + digit * D * 2^(64*e'.val) := by ring
          rw [hscale]
          linarith only [hN, hNeq]
        · intro i hi
          rw [hqw' i (by omega) (by omega)]
          exact hqw i (by omega)
        · have hiterend : iter.iter.end = e := by have h := congrArg (fun it => it.iter.end) hiter; simpa using h
          simp only [hiterend, he'v]
          omega)
  unfold U256Muldiv.div_loop1 at h
  refine hpost _ ?_ (df, qf) h
  exact ⟨e0, rfl, he0m, (by simp [hq0v, hN0def]), hbound0, hq0w⟩

theorem words_zero_of_v_zero (x : U) (hv : v x = 0) (i : Nat) (hi : i < 4) :
    w x i = 0 := by
  have h := v_eq_w x
  rw [hv] at h
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl <;> omega

theorem shift_left_ext (x : U) (s : Std.U32) (hs : s.val < 64) :
    ∃ y : U, U256Muldiv.shift_left x s = ok y ∧
      (w x 3 / 2^(64 - s.val)) * 2^256 + v y = v x * 2^s.val ∧
      ∀ j, j < 4 → w y j = (w x j * 2^s.val) % 2^64 +
        (if j = 0 then 0 else w x (j-1) / 2^(64 - s.val)) := by
  obtain ⟨y, hy, hyv, hyw⟩ := shift_left_spec x s hs
  refine ⟨y, hy, ?_, hyw⟩
  have hAB : 2^(64 - s.val) * 2^s.val = 2^64 := by
    rw [← pow_add]
    congr 1
    omega
  have hword : ∀ j, (w x j * 2^s.val) % 2^64
      + (w x j / 2^(64 - s.val)) * 2^64 = w x j * 2^s.val := by
    intro j
    have hdm := Nat.div_add_mod (w x j) (2^(64 - s.val))
    have hlt : w x j % 2^(64 - s.val) * 2^s.val < 2^64 := by
      have h1 : w x j % 2^(64 - s.val) < 2^(64 - s.val) :=
        Nat.mod_lt _ (by positivity)
      have h2 : (w x j % 2^(64 - s.val)) * 2^s.val
          < 2^(64 - s.val) * 2^s.val :=
        (Nat.mul_lt_mul_right (by positivity)).mpr h1
      rwa [hAB] at h2
    have hdecomp : w x j * 2^s.val
        = (w x j / 2^(64 - s.val)) * 2^64
          + (w x j % 2^(64 - s.val)) * 2^s.val := by
      have h3 : w x j * 2^s.val
          = (2^(64 - s.val) * (w x j / 2^(64 - s.val))
            + w x j % 2^(64 - s.val)) * 2^s.val := by rw [hdm]
      rw [h3]
      have h4 : 2^(64 - s.val) * (w x j / 2^(64 - s.val)) * 2^s.val
          = (w x j / 2^(64 - s.val)) * 2^64 := by
        calc 2^(64 - s.val) * (w x j / 2^(64 - s.val)) * 2^s.val
            = (w x j / 2^(64 - s.val)) * (2^(64 - s.val) * 2^s.val) := by ring
          _ = (w x j / 2^(64 - s.val)) * 2^64 := by rw [hAB]
      rw [add_mul, h4]
    have hmod : (w x j * 2^s.val) % 2^64
        = (w x j % 2^(64 - s.val)) * 2^s.val := by
      rw [hdecomp, Nat.add_comm, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hlt]
    rw [hmod]
    linarith only [hdecomp]
  have hy0 : w y 0 = (w x 0 * 2^s.val) % 2^64 := by
    simpa using hyw 0 (by omega)
  have hy1 : w y 1 = (w x 1 * 2^s.val) % 2^64 + w x 0 / 2^(64 - s.val) := by
    simpa using hyw 1 (by omega)
  have hy2 : w y 2 = (w x 2 * 2^s.val) % 2^64 + w x 1 / 2^(64 - s.val) := by
    simpa using hyw 2 (by omega)
  have hy3 : w y 3 = (w x 3 * 2^s.val) % 2^64 + w x 2 / 2^(64 - s.val) := by
    simpa using hyw 3 (by omega)
  have hw0 := hword 0
  have hw1 := hword 1
  have hw2 := hword 2
  have hw3 := hword 3
  have hvx := v_eq_w x
  have hvy := v_eq_w y
  rw [hy0, hy1, hy2, hy3] at hvy
  have hscale : v x * 2^s.val
      = w x 0 * 2^s.val + 2^64 * (w x 1 * 2^s.val)
        + 2^128 * (w x 2 * 2^s.val) + 2^192 * (w x 3 * 2^s.val) := by
    rw [hvx]; ring
  omega

theorem div_spec (n d : U) (rr : Bool) (q r : U)
    (h : U256Muldiv.div n d rr = ok (q, r)) :
    v q = v n / v d ∧ v r = (if rr then v n % v d else 0) := by
  obtain ⟨kn, hkn, hkn4, hknzero, hknne0⟩ := num_words_spec n
  obtain ⟨kd, hkd, hkd4, hkdzero, hkdne'⟩ := num_words_spec d
  obtain ⟨quot0, hnew, hquot0v⟩ := new_eq 0#u128 0#u128
  simp at hquot0v
  by_cases hkd0 : kd.val = 0
  · exfalso
    have hkd0' : kd = 0#usize := UScalar.eq_of_val_eq (by simp [hkd0])
    simp [U256Muldiv.div, copy_eq, hnew, hkn, hkd, massert, hkd0',
      -U256Muldiv.div_loop0.eq_1, -U256Muldiv.div_loop1.eq_1,
      -Aeneas.Std.loop.eq_1] at h
  have hkd1 : 1 ≤ kd.val := by omega
  have hdtopne : w d (kd.val - 1) ≠ 0 := by
    rcases hkdne' with h0|h0
    · omega
    · exact h0
  have hdpos : 0 < v d := v_pos_of_num d kd.val hkd1 hkd4 hdtopne
  have hkdne : ¬ kd = 0#usize := by
    intro hh
    apply hkd0
    have := congrArg UScalar.val hh
    simpa using this
  by_cases hkn0 : kn.val = 0
  · -- dividend zero
    have hkn0' : kn = 0#usize := UScalar.eq_of_val_eq (by simp [hkn0])
    have hvn : v n = 0 := v_eq_zero_of_zero_above n (by
      intro i hi hi4
      exact hknzero i (by omega) hi4)
    simp [U256Muldiv.div, copy_eq, hnew, hkn, hkd, massert, hkdne, hkd0, hkn0',
      -U256Muldiv.div_loop0.eq_1, -U256Muldiv.div_loop1.eq_1,
      -Aeneas.Std.loop.eq_1] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [hvn, hquot0v]
  have hkn1 : 1 ≤ kn.val := by omega
  have hknne : ¬ kn = 0#usize := by
    intro hh
    apply hkn0
    have := congrArg UScalar.val hh
    simpa using this
  by_cases hlt : kn.val < kd.val
  · -- dividend < divisor
    have hvlt : v n < v d := by
      have h1 : v n < 2^(64*kn.val) :=
        v_lt_pow_of_zero_above n kn.val hkn4 hknzero
      have h2 : 2^(64*(kd.val-1)) ≤ v d :=
        pow_le_v_of_word_ne d kd.val hkd1 hkd4 hdtopne
      have h3 : 2^(64*kn.val) ≤ 2^(64*(kd.val-1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlt' : kn < kd := hlt
    cases hrr : rr <;> simp only [hrr] at h <;> simp [U256Muldiv.div, copy_eq, hnew, hkn, hkd, massert, hkdne, hkd0, hknne,
        hlt', hlt,
        -U256Muldiv.div_loop0.eq_1, -U256Muldiv.div_loop1.eq_1,
        -Aeneas.Std.loop.eq_1] at h
    · obtain ⟨rfl, rfl⟩ := h
      simp [hquot0v, Nat.div_eq_of_lt hvlt]
    · obtain ⟨rfl, rfl⟩ := h
      simp [hquot0v, Nat.div_eq_of_lt hvlt, Nat.mod_eq_of_lt hvlt]
  have hge : kd.val ≤ kn.val := by omega
  have hge' : ¬ kn < kd := by omega
  by_cases hkn3 : kn.val < 3
  · -- u128 path
    have hw2n : w n 2 = 0 := hknzero 2 (by omega) (by omega)
    have hw3n : w n 3 = 0 := hknzero 3 (by omega) (by omega)
    have hw2d : w d 2 = 0 := hkdzero 2 (by omega) (by omega)
    have hw3d : w d 3 = 0 := hkdzero 3 (by omega) (by omega)
    obtain ⟨zn, hzn, hznv⟩ := try_into_u128_spec n hw2n hw3n
    obtain ⟨zd, hzd, hzdv⟩ := try_into_u128_spec d hw2d hw3d
    obtain ⟨zq, hzq, hzqv⟩ := div_u128_ex zn zd (by rw [hzdv]; omega)
    obtain ⟨zr, hzr, hzrv⟩ := rem_u128_ex zn zd (by rw [hzdv]; omega)
    obtain ⟨uq, huq, huqv⟩ := new_eq 0#u128 zq
    obtain ⟨ur, hur, hurv⟩ := new_eq 0#u128 zr
    simp at huqv hurv
    have hkn3' : kn < 3#usize := hkn3
    cases hrr : rr <;> simp only [hrr] at h <;> simp [U256Muldiv.div, copy_eq, hnew, hkn, hkd, massert, hkdne, hkd0, hknne,
        hge', hkn3', hkn3, (show ¬ kn.val < kd.val by omega), hzn, hzd, hzq, hzr, huq, hur,
        core.result.Result.unwrap,
        -U256Muldiv.div_loop0.eq_1, -U256Muldiv.div_loop1.eq_1,
        -Aeneas.Std.loop.eq_1] at h
    · obtain ⟨rfl, rfl⟩ := h
      simp [huqv, hzqv, hznv, hzdv, hquot0v]
    · obtain ⟨rfl, rfl⟩ := h
      simp [huqv, hurv, hzqv, hzrv, hznv, hzdv]
  have hkn3ge : 3 ≤ kn.val := by omega
  have hkn3' : ¬ kn < 3#usize := by
    intro hh
    have : kn.val < 3 := hh
    omega
  by_cases hkd1eq : kd.val = 1
  · -- divisor one word
    have hkd1' : kd = 1#usize := UScalar.eq_of_val_eq (by simp [hkd1eq])
    have hw0d : w d 0 ≠ 0 := by
      have := hdtopne
      rwa [hkd1eq] at this
    have hvd : v d = w d 0 := by
      rw [v_eq_w, hkdzero 1 (by omega) (by omega),
        hkdzero 2 (by omega) (by omega), hkdzero 3 (by omega) (by omega)]
      simp
    obtain ⟨q1, k, hloop, heq, hklt⟩ := div_loop0_spec d n quot0 kn hkn4 hw0d
      (fun j _ => words_zero_of_v_zero quot0 hquot0v j (by omega))
      (by rw [low_eq_v_of_zero_above n kn.val hkn4 hknzero, hquot0v]; simp)
    obtain ⟨uk, huk, hukv⟩ := new_eq 0#u128 k
    simp at hukv
    have hrev : core.iter.traits.iterator.Iterator.rev.trait_default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          (core.ops.range.Range.Insts.DoubleEndedIterator
            core.iter.range.StepUsize)
          ⟨0#usize, kn⟩
        = ok ⟨⟨0#usize, kn⟩⟩ := by
      simp [core.iter.traits.iterator.Iterator.rev.trait_default,
        core.iter.traits.iterator.Iterator.rev.default]
    have hqeq : v q1 = v n / v d := by
      rw [hvd]
      exact (Nat.div_eq_of_lt_le (by omega) (by
        have h1 : v n < (v q1 + 1) * w d 0 := by
          rw [heq]
          have : (v q1 + 1) * w d 0 = v q1 * w d 0 + w d 0 := by ring
          omega
        omega)).symm
    have hkeq : k.val = v n % v d := by
      rw [hvd]
      have h1 : v n = k.val + v q1 * w d 0 := by omega
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hklt]
    cases hrr : rr <;> simp only [hrr] at h <;> simp [U256Muldiv.div, copy_eq, hnew, hkn, hkd, massert, hkdne, hkd0, hknne,
        hge', hkn3', hkd1', hkn0, hkd1eq, (show ¬ kn.val < kd.val by omega), (show ¬ kn.val < 3 by omega), hrev, hloop, huk,
        -U256Muldiv.div_loop0.eq_1, -U256Muldiv.div_loop1.eq_1,
        -Aeneas.Std.loop.eq_1] at h
    · obtain ⟨rfl, rfl⟩ := h
      simp [hqeq, hquot0v]
    · obtain ⟨rfl, rfl⟩ := h
      simp [hqeq, hukv, hkeq]
  -- Knuth D
  have hm2 : 2 ≤ kd.val := by omega
  have hkd1ne : ¬ kd = 1#usize := by
    intro hh
    apply hkd1eq
    have := congrArg UScalar.val hh
    simpa using this
  obtain ⟨i, hi, hiv⟩ := sub_ex kd 1#usize (by simp; omega)
  simp at hiv
  obtain ⟨i1, hi1, hi1v⟩ := get_word_eq d i (by omega)
  rw [hiv] at hi1v
  obtain ⟨hslt, hsge, hslt2⟩ := leading_zeros_spec i1 (by rw [hi1v]; exact hdtopne)
  rw [hi1v] at hsge hslt2
  set s := core.num.U64.leading_zeros i1 with hsdef
  obtain ⟨i2, hi2, hi2v⟩ := sub_ex kn 1#usize (by simp; omega)
  simp at hi2v
  obtain ⟨i3, hi3, hi3v⟩ := get_word_eq n i2 (by omega)
  rw [hi2v] at hi3v
  have hntopne : w n (kn.val - 1) ≠ 0 := by
    rcases hknne0 with h0|h0
    · omega
    · exact h0
  obtain ⟨hb_lt, hb_ge, hb_lt2⟩ :=
    leading_zeros_spec i3 (by rw [hi3v]; exact hntopne)
  rw [hi3v] at hb_ge hb_lt2
  set b := core.num.U64.leading_zeros i3 with hbdef
  -- carry
  obtain ⟨carry, hcarryeq, hcarryv⟩ :
      ∃ carry : Std.U64,
        (if kn = NUM_WORDS then
          if b < s then do
            let i4 ← Array.index_usize n.items i2
            let i5 ← U64_RESOLUTION - s
            let c ← i4 >>> i5
            ok (n, c)
          else ok (n, 0#u64)
        else ok (n, 0#u64)) = ok (n, carry) ∧
        carry.val = w n 3 / 2^(64 - s.val) := by
    by_cases hkn4eq : kn.val = 4
    · have hknNUM : kn = NUM_WORDS :=
        UScalar.eq_of_val_eq (by simp [NUM_WORDS, hkn4eq])
      by_cases hbs : b.val < s.val
      · have hbs' : b < s := hbs
        have hlen : n.items.val.length = 4 := by
          have := n.items.property; simp at this ⊢
        obtain ⟨i4, hi4, hi4v⟩ := spec_ok_exists
          (Array.index_usize_spec n.items i2 (by simp [hlen, hi2v]; omega))
        have hi4v' : i4.val = w n 3 := by
          rw [hi4v]
          simp [w, List.getElem!_eq_getElem?_getD, hlen, hi2v, hkn4eq]
        obtain ⟨i5, hi5, hi5v⟩ := sub_ex U64_RESOLUTION s (by
          simp [U64_RESOLUTION]; omega)
        simp [U64_RESOLUTION] at hi5v
        obtain ⟨c, hc, hcv⟩ := shr64_ex i4 i5 (by omega)
        refine ⟨c, ?_, ?_⟩
        · simp [hknNUM, hbs', hi4, hi5, hc]
        · rw [hcv, hi5v, hi4v']
      · have hbs' : ¬ b < s := by omega
        refine ⟨0#u64, by simp [hknNUM, hbs'], ?_⟩
        have hlt3 : w n 3 < 2^(64 - s.val) := by
          have h1 : w n 3 * 2^s.val ≤ w n 3 * 2^b.val :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
          have h2 : w n 3 * 2^s.val < 2^64 := by
            have hkn4' : kn.val - 1 = 3 := by omega
            rw [hkn4'] at hb_lt2
            omega
          by_contra hcon
          push Not at hcon
          have h3 : 2^(64 - s.val) * 2^s.val ≤ w n 3 * 2^s.val :=
            Nat.mul_le_mul_right _ hcon
          have h4 : 2^(64 - s.val) * 2^s.val = 2^64 := by
            rw [← pow_add]; congr 1; omega
          omega
        simp [Nat.div_eq_of_lt hlt3]
    · have hknNUM : ¬ kn = NUM_WORDS := by
        intro hh
        apply hkn4eq
        have := congrArg UScalar.val hh
        simpa [NUM_WORDS] using this
      refine ⟨0#u64, by simp [hknNUM], ?_⟩
      have hw3 : w n 3 = 0 := hknzero 3 (by omega) (by omega)
      simp [hw3]
  obtain ⟨n', hn', hn'v, hn'w⟩ := shift_left_ext n s hslt
  obtain ⟨d', hd', hd'v, hd'w⟩ := shift_left_ext d s hslt
  have hcarryd : w d 3 / 2^(64 - s.val) = 0 := by
    by_cases hkd4eq : kd.val = 4
    · have hlt3 : w d 3 < 2^(64 - s.val) := by
        by_contra hcon
        push Not at hcon
        have h3 : 2^(64 - s.val) * 2^s.val ≤ w d 3 * 2^s.val :=
          Nat.mul_le_mul_right _ hcon
        have h4 : 2^(64 - s.val) * 2^s.val = 2^64 := by
          rw [← pow_add]; congr 1; omega
        have h5 : kd.val - 1 = 3 := by omega
        rw [h5] at hslt2
        omega
      exact Nat.div_eq_of_lt hlt3
    · have hw3 : w d 3 = 0 := hkdzero 3 (by omega) (by omega)
      simp [hw3]
  rw [hcarryd] at hd'v
  simp only [Nat.zero_mul, Nat.zero_add] at hd'v
  have hd'top : 2^63 ≤ w d' (kd.val - 1) := by
    have h1 := hd'w (kd.val - 1) (by omega)
    rw [if_neg (by omega : ¬ kd.val - 1 = 0)] at h1
    rw [h1, Nat.mod_eq_of_lt hslt2]
    exact le_trans hsge (Nat.le_add_right _ _)
  have hd'above : ∀ i, kd.val ≤ i → i < 4 → w d' i = 0 := by
    intro i hi hi4
    have h1 := hd'w i hi4
    rw [if_neg (by omega : ¬ i = 0)] at h1
    have hwi : w d i = 0 := hkdzero i hi hi4
    by_cases him : i = kd.val
    · subst him
      rw [h1, hwi]
      simp only [Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
      have hlt3 : w d (kd.val - 1) < 2^(64 - s.val) := by
        by_contra hcon
        push Not at hcon
        have h3 : 2^(64 - s.val) * 2^s.val ≤ w d (kd.val - 1) * 2^s.val :=
          Nat.mul_le_mul_right _ hcon
        have h4 : 2^(64 - s.val) * 2^s.val = 2^64 := by
          rw [← pow_add]; congr 1; omega
        omega
      have hidx : kd.val - 1 = kd.val - 1 := rfl
      rw [show kd.val - 1 = kd.val - 1 from rfl]
      exact Nat.div_eq_of_lt hlt3
    · have hwi1 : w d (i - 1) = 0 := hkdzero (i - 1) (by omega) (by omega)
      rw [h1, hwi, hwi1]
      simp
  obtain ⟨i4, hi4, hi4v⟩ := sub_ex kn kd (by omega)
  obtain ⟨e0, he0, he0v⟩ := add_usize_ex i4 1#usize (by simp [hi4v]; omega)
  simp [hi4v] at he0v
  have hrev : core.iter.traits.iterator.Iterator.rev.trait_default
        (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
        (core.ops.range.Range.Insts.DoubleEndedIterator
          core.iter.range.StepUsize)
        ⟨0#usize, e0⟩
      = ok ⟨⟨0#usize, e0⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default]
  have hbound0 : carry.val * 2^256 + v n'
      < v d' * 2^(64*e0.val) := by
    rw [hcarryv, hn'v, hd'v, he0v]
    have h1 : v n < 2^(64*kn.val) :=
      v_lt_pow_of_zero_above n kn.val hkn4 hknzero
    have h2 : 2^(64*(kd.val-1)) ≤ v d :=
      pow_le_v_of_word_ne d kd.val hkd1 hkd4 hdtopne
    have h3 : 2^(64*kn.val)
        ≤ v d * 2^(64*(kn.val - kd.val + 1)) := by
      have h4 : 2^(64*(kd.val-1)) * 2^(64*(kn.val - kd.val + 1))
          = 2^(64*kn.val) := by
        rw [← pow_add]
        congr 1
        have : kd.val - 1 + (kn.val - kd.val + 1) = kn.val := by omega
        omega
      calc 2^(64*kn.val)
          = 2^(64*(kd.val-1)) * 2^(64*(kn.val - kd.val + 1)) := h4.symm
        _ ≤ v d * 2^(64*(kn.val - kd.val + 1)) :=
            Nat.mul_le_mul_right _ h2
    have h5 : v n * 2^s.val
        < (v d * 2^(64*(kn.val - kd.val + 1))) * 2^s.val :=
      (Nat.mul_lt_mul_right (by positivity)).mpr (by omega)
    have h6 : (v d * 2^(64*(kn.val - kd.val + 1))) * 2^s.val
        = v d * 2^s.val * 2^(64*(kn.val - kd.val + 1)) := by ring
    omega
  -- extract loop result from h
  unfold U256Muldiv.div at h
  simp only [copy_eq, hnew, hkn, hkd, massert, hkdne, hkd0,
    if_neg hknne, if_neg hge', if_neg hkn3', if_neg hkd1ne,
    hi, hi1, hi2, hi3, hcarryeq, hn', hd', hi4, he0, hrev,
    ← hsdef, ← hbdef, lift,
    Aeneas.Std.bind_ok] at h
  simp only [if_pos (show ¬False from fun h => h), Aeneas.Std.bind_ok] at h
  change (do
      let dividend2 ← U256Muldiv.shift_left n s
      let (dividend3, quotient1) ←
        U256Muldiv.div_loop1 ⟨⟨0#usize, e0⟩⟩ d'
          dividend2 quot0 kd carry
      if rr = true then do
          let dividend4 ← U256Muldiv.shift_right dividend3 s
          ok (quotient1, dividend4)
        else ok (quotient1, quot0)) = ok (q, r) at h
  simp only [hn', Aeneas.Std.bind_ok] at h
  obtain ⟨⟨df, qf⟩, hloop, hrest⟩ := bind_ok_inv h
  obtain ⟨hNeq, hdf_lt⟩ := div_loop1_spec d' kd e0 n' quot0 carry hm2 hkd4
    (by omega) hd'top hd'above hquot0v
    (fun j _ => words_zero_of_v_zero quot0 hquot0v j (by omega))
    hbound0 df qf hloop
  rw [hcarryv, hn'v, hd'v] at hNeq
  -- v n = v qf * v d + rem, rem < v d, where rem * 2^s = v df
  have hApos : 0 < 2^s.val := by positivity
  have hrem_dvd : v df = (v n - v qf * v d) * 2^s.val := by
    have h1 : v qf * (v d * 2^s.val) = (v qf * v d) * 2^s.val := by ring
    rw [h1] at hNeq
    have h2 : v qf * v d ≤ v n := by
      by_contra hcon
      push Not at hcon
      have h3 : v n * 2^s.val < (v qf * v d) * 2^s.val :=
        (Nat.mul_lt_mul_right hApos).mpr hcon
      omega
    have h3 : (v n - v qf * v d) * 2^s.val
        = v n * 2^s.val - (v qf * v d) * 2^s.val :=
      Nat.sub_mul (v n) (v qf * v d) (2^s.val)
    omega
  have hrem_lt : v n - v qf * v d < v d := by
    by_contra hcon
    push Not at hcon
    have h1 : v d * 2^s.val ≤ (v n - v qf * v d) * 2^s.val :=
      Nat.mul_le_mul_right _ hcon
    omega
  have hvn_eq : v n = v qf * v d + (v n - v qf * v d) := by
    have h2 : v qf * v d ≤ v n := by
      by_contra hcon
      push Not at hcon
      have h3 : v n * 2^s.val < (v qf * v d) * 2^s.val :=
        (Nat.mul_lt_mul_right hApos).mpr hcon
      have h1 : v qf * (v d * 2^s.val) = (v qf * v d) * 2^s.val := by ring
      omega
    omega
  have hqeq : v qf = v n / v d := by
    symm
    apply Nat.div_eq_of_lt_le
    · omega
    · have h1 : v n < (v qf + 1) * v d := by
        rw [hvn_eq]
        have h2 : (v qf + 1) * v d = v qf * v d + v d := by ring
        omega
      omega
  have hremeq : v n - v qf * v d = v n % v d := by
    have h1 : v n = (v n - v qf * v d) + v qf * v d := by omega
    calc v n - v qf * v d = (v n - v qf * v d) % v d :=
          (Nat.mod_eq_of_lt hrem_lt).symm
      _ = ((v n - v qf * v d) + v qf * v d) % v d :=
          (Nat.add_mul_mod_self_right _ _ _).symm
      _ = v n % v d := by rw [← h1]
  cases hrr : rr <;> rw [hrr] at hrest
  · simp only [Bool.false_eq_true, if_false, Aeneas.Std.bind_ok] at hrest
    obtain ⟨rfl, rfl⟩ := Result.ok_injective hrest.symm
    simp [hqeq, hquot0v]
  · obtain ⟨r0, hr0, hr0v, -⟩ := shift_right_spec df s hslt
    change (do
        let dividend4 ← U256Muldiv.shift_right df s
        ok (qf, dividend4)) = ok (q, r) at hrest
    simp only [hr0, Aeneas.Std.bind_ok] at hrest
    obtain ⟨rfl, rfl⟩ := Result.ok_injective hrest.symm
    refine ⟨hqeq, ?_⟩
    rw [hr0v, hrem_dvd, Nat.mul_div_cancel _ hApos, hremeq]
    simp
end B030
end
section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

namespace B033
open B030
open orca_whirlpool_math

abbrev U := math.u256_math.U256Muldiv
notation "V" => B030.v
notation "W" => B030.w

theorem ceil_char {N D v : Nat} (hD : 0 < D)
    (hv : v = N / D + (if N % D = 0 then 0 else 1)) :
    N ≤ v * D ∧ (v = 0 ∨ (v - 1) * D < N) := by
  have hmod : N % D < D := Nat.mod_lt N hD
  have hdecomp : N / D * D + N % D = N := by rw [mul_comm]; exact Nat.div_add_mod N D
  by_cases hr : N % D = 0
  · rw [if_pos hr] at hv
    constructor
    · rw [hv]; simp only [add_zero]; omega
    · by_cases hq : N / D = 0
      · left; rw [hv, hq]
      · right
        have : (N / D - 1) * D + D = N / D * D := by
          rw [← Nat.succ_mul]; congr 1; omega
        rw [hv]; simp only [add_zero]; omega
  · rw [if_neg hr] at hv
    constructor
    · have h1 : (N / D + 1) * D = N / D * D + D := by ring
      calc N = N / D * D + N % D := hdecomp.symm
        _ ≤ N / D * D + D := Nat.add_le_add_left (le_of_lt hmod) _
        _ = (N / D + 1) * D := h1.symm
        _ = v * D := by rw [hv]
    · right
      have h1 : N / D + 1 - 1 = N / D := Nat.add_sub_cancel _ _
      rw [hv, h1]
      have h2 : N / D * D < N / D * D + N % D :=
        Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hr)
      rw [hdecomp] at h2
      exact h2

theorem floor_char {N D v : Nat} (hD : 0 < D) (hv : v = N / D) :
    v * D ≤ N ∧ N < (v + 1) * D := by
  have hmod : N % D < D := Nat.mod_lt N hD
  have hdecomp : N / D * D + N % D = N := by rw [mul_comm]; exact Nat.div_add_mod N D
  constructor
  · rw [hv]; omega
  · have : (N / D + 1) * D = N / D * D + D := by ring
    rw [hv, this]; omega

-- Inversion of the Aeneas Try-branch pattern.
theorem branch_inv {T E : Type} {r : core.result.Result T E}
    {cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ val, r = core.result.Result.Ok val ∧
      cf = core.ops.control_flow.ControlFlow.Continue val) ∨
    (∃ e, r = core.result.Result.Err e ∧
      cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e)) := by
  cases r with
  | Ok val =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact Or.inl ⟨val, rfl, (Result.ok_injective h).symm⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at h
    exact Or.inr ⟨e, rfl, (Result.ok_injective h).symm⟩

theorem from_residual_ne_ok {F E S : Type} {inst : core.convert.From F E}
    {e : E} {s : S} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      S inst (core.result.Result.Err e) ≠ ok (core.result.Result.Ok s) := by
  intro h
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨v, -, h⟩ := bind_ok_inv h
  simp at h

theorem checked_mul_some {x y z : Std.U128}
    (h : U128.checked_mul x y = some z) :
    z.val = x.val * y.val ∧ x.val * y.val < 2^128 := by
  have hspec := U128.checked_mul_bv_spec x y
  rw [h] at hspec
  refine ⟨hspec.2.1, by have := hspec.1; simp only [U128.max_eq] at this; omega⟩

theorem checked_mul_none {x y : Std.U128}
    (h : U128.checked_mul x y = none) :
    2^128 ≤ x.val * y.val := by
  have hspec := U128.checked_mul_bv_spec x y
  rw [h] at hspec
  simp only [U128.max_eq] at hspec
  omega

theorem try_from_u64_inv {x : Std.U128} {v : Std.U64}
    (h : U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from x =
      ok (core.result.Result.Ok v)) :
    v.val = x.val ∧ x.val < 2^64 := by
  unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
    core.num.tryFromUScalar at h
  split at h
  · rename_i hb
    have h2 := Result.ok_injective h
    have h3 : v = UScalar.cast .U64 x := by
      have := congrArg (fun r => match r with
        | core.result.Result.Ok a => a
        | core.result.Result.Err _ => v) h2
      simpa using this.symm
    subst h3
    rw [cast_u128_u64]
    have hb2 : x.val ≤ 2^64 - 1 := by simpa [UScalar.max, U64.max_eq] using hb
    constructor
    · rw [Nat.mod_eq_of_lt (by omega)]
    · omega
  · simp at h

theorem shr_ok_any {ty sty : UScalarTy} {x z : UScalar ty} {s : UScalar sty}
    (h : x >>> s = ok z) :
    s.val < ty.numBits ∧ z.val = x.val / 2^s.val := by
  simp only [HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight] at h
  split at h
  · rename_i hs
    have h2 := Result.ok_injective h; subst h2
    refine ⟨hs, ?_⟩
    rw [show (⟨x.bv.ushiftRight s.val⟩ : UScalar ty).val =
      (x.bv.ushiftRight s.val).toNat from rfl]
    simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      ← UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]
  · simp at h

theorem shl_ok_any {ty sty : UScalarTy} {x z : UScalar ty} {s : UScalar sty}
    (h : x <<< s = ok z) :
    s.val < ty.numBits ∧ z.val = (x.val * 2^s.val) % 2^ty.numBits := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft] at h
  split at h
  · rename_i hs
    have h2 := Result.ok_injective h; subst h2
    refine ⟨hs, ?_⟩
    rw [show (⟨x.bv.shiftLeft s.val⟩ : UScalar ty).val =
      (x.bv.shiftLeft s.val).toNat from rfl]
    simp only [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft,
      ← UScalar.bv_toNat, Nat.shiftLeft_eq]
  · simp at h

-- checked_mul_div_round_up_if, Ok case: exact floor/ceil of n0*n1/d.
theorem checked_mul_div_ru_inv {n0 n1 d v : Std.U128} {ru : Bool}
    (h : math.bit_math.checked_mul_div_round_up_if n0 n1 d ru =
      ok (core.result.Result.Ok v)) :
    d.val ≠ 0 ∧ n0.val * n1.val < 2^128 ∧
    v.val = n0.val * n1.val / d.val +
      (if ru = true ∧ n0.val * n1.val % d.val ≠ 0 then 1 else 0) := by
  unfold math.bit_math.checked_mul_div_round_up_if at h
  split at h
  · simp at h
  · rename_i hd
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    simp only [lift] at ho
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
    obtain ⟨val, hr2, rfl⟩ : ∃ val, r = core.result.Result.Ok val ∧
        cf = core.ops.control_flow.ControlFlow.Continue val := by
      rcases branch_inv hcf with h1 | ⟨e, -, rfl⟩
      · exact h1
      · exact absurd h from_residual_ne_ok
    rw [hr2] at hr
    cases o with
    | none => simp [core.option.Option.ok_or] at hr
    | some p =>
      simp only [core.option.Option.ok_or] at hr
      have hp : p = val := by
        have h2 := Result.ok_injective hr
        simpa using h2
      subst hp
      obtain ⟨hpval, hpbound⟩ := checked_mul_some (Result.ok_injective ho)
      have hdval : d.val ≠ 0 := by
        intro hd0
        apply hd
        apply UScalar.eq_of_val_eq
        simp [hd0]
      refine ⟨hdval, hpbound, ?_⟩
      obtain ⟨n, hn, h⟩ := bind_ok_inv h
      obtain ⟨-, hnval⟩ := div_ok hn
      cases ru with
      | false =>
        simp only [Bool.false_eq_true, if_false] at h ⊢
        have h2 := Result.ok_injective h
        have h3 : v = n := by simpa using h2.symm
        subst h3
        rw [hnval, hpval]
        simp
      | true =>
        simp only [] at h
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        obtain ⟨-, hival⟩ := rem_ok hi
        by_cases hi0 : i.val = 0
        · have hi02 : ¬ i > 0#u128 := by simp [hi0]
          rw [if_neg hi02] at h
          have h2 := Result.ok_injective h
          have h3 : v = n := by simpa using h2.symm
          subst h3
          rw [hnval, hpval]
          have hmod : n0.val * n1.val % d.val = 0 := by
            rw [← hpval, ← hival]; exact hi0
          simp [hmod]
        · have hi02 : i > 0#u128 := by
            show (0#u128).val < i.val; simp; omega
          rw [if_pos hi02] at h
          obtain ⟨n2, hn2, h⟩ := bind_ok_inv h
          obtain ⟨hn2val, -⟩ := add_ok hn2
          have h2 := Result.ok_injective h
          have h3 : v = n2 := by simpa using h2.symm
          subst h3
          rw [hn2val, hnval, hpval]
          have hmod : n0.val * n1.val % d.val ≠ 0 := by
            rw [← hpval, ← hival]; exact hi0
          simp [hmod]

theorem checked_mul_div_inv {n0 n1 d v : Std.U128}
    (h : math.bit_math.checked_mul_div n0 n1 d =
      ok (core.result.Result.Ok v)) :
    d.val ≠ 0 ∧ n0.val * n1.val < 2^128 ∧
    v.val = n0.val * n1.val / d.val := by
  unfold math.bit_math.checked_mul_div at h
  obtain ⟨h1, h2, h3⟩ := checked_mul_div_ru_inv h
  refine ⟨h1, h2, by simpa using h3⟩

theorem checked_mul_div_round_up_inv {n0 n1 d v : Std.U128}
    (h : math.bit_math.checked_mul_div_round_up n0 n1 d =
      ok (core.result.Result.Ok v)) :
    d.val ≠ 0 ∧ n0.val * n1.val < 2^128 ∧
    v.val = n0.val * n1.val / d.val +
      (if n0.val * n1.val % d.val = 0 then 0 else 1) := by
  unfold math.bit_math.checked_mul_div_round_up at h
  obtain ⟨h1, h2, h3⟩ := checked_mul_div_ru_inv h
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  by_cases hm : n0.val * n1.val % d.val = 0 <;> simp [hm]

-- div_round_up_if, Ok case.
theorem div_ru_inv {n d v : Std.U128} {ru : Bool}
    (h : math.bit_math.div_round_up_if n d ru =
      ok (core.result.Result.Ok v)) :
    d.val ≠ 0 ∧
    v.val = n.val / d.val +
      (if ru = true ∧ n.val % d.val ≠ 0 then 1 else 0) := by
  unfold math.bit_math.div_round_up_if at h
  split at h
  · simp at h
  · rename_i hd
    have hdval : d.val ≠ 0 := by
      intro hd0; apply hd; apply UScalar.eq_of_val_eq; simp [hd0]
    refine ⟨hdval, ?_⟩
    obtain ⟨q, hq, h⟩ := bind_ok_inv h
    obtain ⟨-, hqval⟩ := div_ok hq
    cases ru with
    | false =>
      simp only [Bool.false_eq_true, if_false] at h ⊢
      have h2 := Result.ok_injective h
      have h3 : v = q := by simpa using h2.symm
      subst h3; rw [hqval]; simp
    | true =>
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      obtain ⟨-, hival⟩ := rem_ok hi
      by_cases hi0 : i.val = 0
      · have hi02 : ¬ i > 0#u128 := by simp [hi0]
        rw [if_neg hi02] at h
        have h2 := Result.ok_injective h
        have h3 : v = q := by simpa using h2.symm
        subst h3; rw [hqval]
        have hmod : n.val % d.val = 0 := by rw [← hival]; exact hi0
        simp [hmod]
      · have hi02 : i > 0#u128 := by
            show (0#u128).val < i.val; simp; omega
        rw [if_pos hi02] at h
        obtain ⟨q1, hq1, h⟩ := bind_ok_inv h
        obtain ⟨hq1val, -⟩ := add_ok hq1
        have h2 := Result.ok_injective h
        have h3 : v = q1 := by simpa using h2.symm
        subst h3; rw [hq1val, hqval]
        have hmod : n.val % d.val ≠ 0 := by rw [← hival]; exact hi0
        simp [hmod]

theorem order_spec (p0 p1 : Std.U128) :
    ∃ a b : Std.U128,
      math.token_math.increasing_price_order p0 p1 = ok (a, b) ∧
      a.val = min p0.val p1.val ∧ b.val = max p0.val p1.val := by
  unfold math.token_math.increasing_price_order
  by_cases hgt : p0.val > p1.val
  · have hgt2 : p0 > p1 := hgt
    rw [if_pos hgt2]
    refine ⟨p1, p0, rfl, ?_, ?_⟩ <;> omega
  · have hgt2 : ¬ p0 > p1 := hgt
    rw [if_neg hgt2]
    refine ⟨p0, p1, rfl, ?_, ?_⟩ <;> omega


theorem delta_b_valid_inv {p0 p1 liq : Std.U128} {ru : Bool} {v : Std.U64}
    (h : math.token_math.try_get_amount_delta_b p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.Valid v))) :
    (ru = true →
      liq.val * (max p0.val p1.val - min p0.val p1.val) ≤ v.val * 2^64 ∧
      (v.val = 0 ∨ (v.val - 1) * 2^64 <
        liq.val * (max p0.val p1.val - min p0.val p1.val))) ∧
    (ru = false →
      v.val * 2^64 ≤ liq.val * (max p0.val p1.val - min p0.val p1.val) ∧
      liq.val * (max p0.val p1.val - min p0.val p1.val) < (v.val + 1) * 2^64) := by
  obtain ⟨a, b, horder, hav, hbv⟩ := order_spec p0 p1
  unfold math.token_math.try_get_amount_delta_b at h
  obtain ⟨⟨lo, hi⟩, hlohi, h⟩ := bind_ok_inv h
  rw [horder] at hlohi
  have hpair : (lo, hi) = (a, b) := (Result.ok_injective hlohi).symm
  obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq lo hi a b).mp hpair
  obtain ⟨n1, hn1, h⟩ := bind_ok_inv h
  obtain ⟨hn1le, hn1val⟩ := sub_ok hn1
  have hdiff : n1.val = max p0.val p1.val - min p0.val p1.val := by
    rw [hn1val, hav, hbv]
  by_cases hliq : liq = 0#u128
  · rw [if_pos hliq] at h
    have hv : v = 0#u64 := by simpa using Result.ok_injective h.symm
    have hliqv : liq.val = 0 := by rw [hliq]; rfl
    subst hv
    constructor <;> intro _ <;> simp [hliqv]
  · rw [if_neg hliq] at h
    by_cases hn1z : n1 = 0#u128
    · rw [if_pos hn1z] at h
      have hv : v = 0#u64 := by simpa using Result.ok_injective h.symm
      have hdiff0 : max p0.val p1.val - min p0.val p1.val = 0 := by
        rw [← hdiff, hn1z]; rfl
      subst hv
      constructor <;> intro _ <;> simp [hdiff0]
    · rw [if_neg hn1z] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      simp only [lift] at ho
      cases o with
      | none => simp at h
      | some p =>
        obtain ⟨hpval, hpbound⟩ := checked_mul_some (Result.ok_injective ho)
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        obtain ⟨-, hival⟩ := shr_ok_any hi
        have hq64 : (math.bit_math.Q64_RESOLUTION).val = 64 := by
          simp [math.bit_math.Q64_RESOLUTION]
        rw [hq64] at hival
        obtain ⟨result, hresult, h⟩ := bind_ok_inv h
        simp only [lift] at hresult
        have hresult2 : result = UScalar.cast .U64 i :=
          (Result.ok_injective hresult).symm
        subst hresult2
        have hresval : (UScalar.cast .U64 i).val = p.val / 2^64 := by
          rw [cast_u128_u64, hival]
          apply Nat.mod_eq_of_lt
          have : p.val / 2^64 < 2^64 := by
            rw [Nat.div_lt_iff_lt_mul (by positivity)]
            have hpbound2 : p.val < 2^128 := by rw [hpval]; exact hpbound
            nlinarith [hpbound2]
          exact this
        obtain ⟨should, hshould, h⟩ := bind_ok_inv h
        have hN : liq.val * (max p0.val p1.val - min p0.val p1.val) = p.val := by
          rw [hpval, hdiff]
        cases ru with
        | false =>
          simp only [Bool.false_eq_true, if_false] at hshould
          have hshould2 : should = false := Result.ok_injective hshould.symm
          subst hshould2
          simp only [Bool.false_eq_true, if_false] at h
          have hv : v = UScalar.cast .U64 i := by
            simpa using Result.ok_injective h.symm
          subst hv
          constructor
          · intro hcontra; simp at hcontra
          · intro _
            have hfc := floor_char (N := p.val) (D := 2^64) (v := p.val / 2^64)
              (by positivity) rfl
            rw [hN, hresval]
            exact hfc
        | true =>
          obtain ⟨i1, hi1, hshould2⟩ := bind_ok_inv hshould
          simp only [lift] at hi1
          have hi1eq : i1 = p &&& math.bit_math.Q64_MASK :=
            (Result.ok_injective hi1).symm
          subst hi1eq
          have hmask : (math.bit_math.Q64_MASK).val = 2^64 - 1 := by
            simp [math.bit_math.Q64_MASK]
          have hi1val : (p &&& math.bit_math.Q64_MASK).val = p.val % 2^64 := by
            simp only [UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
          have hshould3 : should = decide ((p &&& math.bit_math.Q64_MASK) > 0#u128) :=
            (Result.ok_injective hshould2).symm
          subst hshould3
          constructor
          · intro _
            by_cases hmod : p.val % 2^64 = 0
            · have hsh : ¬ ((p &&& math.bit_math.Q64_MASK) > 0#u128) := by
                show ¬ (0#u128).val < (p &&& math.bit_math.Q64_MASK).val
                rw [hi1val, hmod]; simp
              simp only [hsh, decide_false, Bool.false_eq_true, if_false] at h
              have hv : v = UScalar.cast .U64 i := by
                simpa using Result.ok_injective h.symm
              subst hv
              have hcc := ceil_char (N := p.val) (D := 2^64)
                (v := p.val / 2^64) (by positivity) (by rw [if_pos hmod]; simp)
              rw [hN, hresval]
              exact hcc
            · have hsh : ((p &&& math.bit_math.Q64_MASK) > 0#u128) := by
                show (0#u128).val < (p &&& math.bit_math.Q64_MASK).val
                rw [hi1val]; show 0 < p.val % 2^64; omega
              simp only [hsh, decide_true, if_true] at h
              by_cases hmax : UScalar.cast .U64 i = core.num.U64.MAX
              · rw [if_pos hmax] at h
                simp at h
              · rw [if_neg hmax] at h
                obtain ⟨result1, hresult1, h⟩ := bind_ok_inv h
                obtain ⟨hresult1val, -⟩ := add_ok hresult1
                have hv : v = result1 := by
                  simpa using Result.ok_injective h.symm
                subst hv
                have hvval : v.val = p.val / 2^64 + 1 := by
                  rw [hresult1val, hresval]; rfl
                have hcc := ceil_char (N := p.val) (D := 2^64)
                  (v := v.val) (by positivity)
                  (by rw [if_neg hmod, hvval])
                rw [hN]
                exact hcc
          · intro hcontra; simp at hcontra

theorem lo_u128_eq (x : Std.U128) :
    ∃ z : Std.U128,
      orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x =
        ok z ∧ z.val = x.val % 2^64 := by
  refine ⟨x &&& UScalar.cast .U128 core.num.U64.MAX, ?_, ?_⟩
  · simp [orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128,
      math.u256_math.U64_MAX, lift]
  · simp only [UScalar.val_and]
    have hmax : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
      rw [cast_u64_u128]; decide
    rw [hmax, Nat.and_two_pow_sub_one_eq_mod]

theorem hi_u128_eq (x : Std.U128) :
    ∃ z : Std.U128,
      orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x =
        ok z ∧ z.val = x.val / 2^64 := by
  unfold orca_whirlpool_math.U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
  have hres0 : (math.u256_math.U64_RESOLUTION).val = 64 := by
    simp [math.u256_math.U64_RESOLUTION]
  obtain ⟨z, hz, hzval⟩ := spec_ok_exists
    (UScalar.ShiftRight_spec x math.u256_math.U64_RESOLUTION (by rw [hres0]; decide))
  refine ⟨z, hz, ?_⟩
  have h1 := hzval.1
  rw [hres0, Nat.shiftRight_eq_div_pow] at h1
  exact h1

theorem fwd_next_inv {s e : Std.Usize} {o : Option Std.Usize}
    {iter1 : core.ops.range.Range Std.Usize}
    (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize
      ⟨s, e⟩ = ok (o, iter1)) :
    (s.val < e.val ∧ o = some s ∧
      ∃ s' : Std.Usize, s'.val = s.val + 1 ∧ iter1 = ⟨s', e⟩) ∨
    (¬ s.val < e.val ∧ o = none ∧ iter1 = ⟨s, e⟩) := by
  by_cases hs : s.val < e.val
  · obtain ⟨s', hs'val, hnext⟩ := fwd_next s e hs
    rw [hnext] at h
    have hpair := Result.ok_injective h
    obtain ⟨h1, h2⟩ := (Prod.mk.injEq ..).mp hpair
    exact Or.inl ⟨hs, h1.symm, s', hs'val, h2.symm⟩
  · have hnext := fwd_next_none s e hs
    rw [hnext] at h
    have hpair := Result.ok_injective h
    obtain ⟨h1, h2⟩ := (Prod.mk.injEq ..).mp hpair
    exact Or.inr ⟨hs, h1.symm, h2.symm⟩

theorem rev_next_inv {s e : Std.Usize} {o : Option Std.Usize}
    {iter1 : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)}
    (h : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) ⟨⟨s, e⟩⟩ = ok (o, iter1)) :
    (s.val < e.val ∧
      ∃ e' : Std.Usize, e'.val = e.val - 1 ∧ o = some e' ∧
        iter1 = ⟨⟨s, e'⟩⟩) ∨
    (¬ s.val < e.val ∧ o = none ∧ iter1 = ⟨⟨s, e⟩⟩) := by
  by_cases hs : s.val < e.val
  · obtain ⟨e', he'val, hnext⟩ := rev_next s e hs
    rw [hnext] at h
    have hpair := Result.ok_injective h
    obtain ⟨h1, h2⟩ := (Prod.mk.injEq ..).mp hpair
    exact Or.inl ⟨hs, e', he'val, h1.symm, h2.symm⟩
  · have hnext := rev_next_none s e hs
    rw [hnext] at h
    have hpair := Result.ok_injective h
    obtain ⟨h1, h2⟩ := (Prod.mk.injEq ..).mp hpair
    exact Or.inr ⟨hs, h1.symm, h2.symm⟩

theorem index_word_inv {x : U} {i : Std.Usize} {z : Std.U64}
    (hi : i.val < 4) (h : Array.index_usize x.items i = ok z) :
    z.val = W x i.val := by
  obtain ⟨z', hz', hz'val⟩ := get_word_eq x i hi
  unfold math.u256_math.U256Muldiv.get_word at hz'
  rw [h] at hz'
  have : z = z' := Result.ok_injective hz'
  rw [this]; exact hz'val

theorem num_words_val : (math.u256_math.NUM_WORDS).val = 4 := by
  simp [math.u256_math.NUM_WORDS]

-- U256 add: value is the sum modulo 2^256.
theorem add256_inv {x y z : U}
    (h : math.u256_math.U256Muldiv.add x y = ok z) :
    V z = (V x + V y) % 2^256 := by
  obtain ⟨r0, hr0, hr0v⟩ := new_eq 0#u128 0#u128
  have hr0v0 : V r0 = 0 := by simpa using hr0v
  unfold math.u256_math.U256Muldiv.add at h
  obtain ⟨result0, hresult0, h⟩ := bind_ok_inv h
  rw [hr0] at hresult0
  have hresult0eq : r0 = result0 := Result.ok_injective hresult0
  subst hresult0eq
  unfold math.u256_math.U256Muldiv.add_loop at h
  apply loop_ok
    (fun st : core.ops.range.Range Std.Usize × U × Std.U128 =>
      math.u256_math.U256Muldiv.add_loop.body x y st.1 st.2.1 st.2.2)
    (fun st : core.ops.range.Range Std.Usize × U × Std.U128 =>
      ∃ s : Std.Usize, st.1 = ⟨s, math.u256_math.NUM_WORDS⟩ ∧ s.val ≤ 4 ∧
        (∀ i, s.val ≤ i → i < 4 → W st.2.1 i = 0) ∧
        V st.2.1 + st.2.2.val * 2^(64 * s.val) = low x s.val + low y s.val ∧
        st.2.2.val ≤ 1)
    (fun z : U => V z = (V x + V y) % 2^256)
    (fun st : core.ops.range.Range Std.Usize × U × Std.U128 =>
      4 - st.1.start.val)
    _ _ _ z h
  · -- body step
    rintro ⟨iter, result, carry⟩ ⟨s, rfl, hs4, hwords, heq, hcarry⟩ r hr
    dsimp only at hwords heq hcarry
    unfold math.u256_math.U256Muldiv.add_loop.body at hr
    obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := bind_ok_inv hr
    rcases fwd_next_inv hnext with
      ⟨hslt, rfl, s', hs'val, rfl⟩ | ⟨hsge, rfl, rfl⟩
    · -- some s
      rw [num_words_val] at hslt
      obtain ⟨xw, hxw, hr⟩ := bind_ok_inv hr
      obtain ⟨xw', hxw', hxw'val⟩ := get_word_u128_eq x s hslt
      rw [hxw'] at hxw
      have hxweq : xw' = xw := Result.ok_injective hxw
      subst hxweq
      obtain ⟨yw, hyw, hr⟩ := bind_ok_inv hr
      obtain ⟨yw', hyw', hyw'val⟩ := get_word_u128_eq y s hslt
      rw [hyw'] at hyw
      have hyweq : yw' = yw := Result.ok_injective hyw
      subst hyweq
      obtain ⟨i1, hi1, hr⟩ := bind_ok_inv hr
      obtain ⟨hi1val, -⟩ := add_ok hi1
      obtain ⟨t, ht, hr⟩ := bind_ok_inv hr
      obtain ⟨htval, -⟩ := add_ok ht
      obtain ⟨lo, hlo, hr⟩ := bind_ok_inv hr
      obtain ⟨lo', hlo', hlo'val⟩ := lo_eq t
      rw [hlo'] at hlo
      have hloeq : lo' = lo := Result.ok_injective hlo
      subst hloeq
      obtain ⟨result1, hresult1, hr⟩ := bind_ok_inv hr
      obtain ⟨result1', hresult1', hwords1, hv1⟩ := update_word_eq result s hslt lo'
      rw [hresult1'] at hresult1
      have hresult1eq : result1' = result1 := Result.ok_injective hresult1
      subst hresult1eq
      obtain ⟨carry1, hcarry1, hr⟩ := bind_ok_inv hr
      obtain ⟨carry1', hcarry1', hcarry1'val⟩ := hi_u128_eq t
      rw [hcarry1'] at hcarry1
      have hcarry1eq : carry1' = carry1 := Result.ok_injective hcarry1
      subst hcarry1eq
      have hr2 : r = ControlFlow.cont (⟨s', math.u256_math.NUM_WORDS⟩, result1', carry1') :=
        (Result.ok_injective hr).symm
      subst hr2
      have htval2 : t.val = W x s.val + W y s.val + carry.val := by
        dsimp only at htval
        rw [htval, hi1val, hxw'val, hyw'val]
      refine ⟨⟨s', rfl, by omega, ?_, ?_, ?_⟩, by show 4 - s'.val < 4 - s.val; omega⟩
      · intro j hj hj4
        show W result1' j = 0
        rw [hwords1 j hj4]
        have hjs : j ≠ s.val := by omega
        rw [if_neg hjs]
        exact hwords j (by omega) hj4
      · show V result1' + carry1'.val * 2^(64 * s'.val) =
          low x s'.val + low y s'.val
        have hdecomp : t.val = lo'.val + carry1'.val * 2^64 := by
          rw [hlo'val, hcarry1'val, mul_comm (t.val / 2^64) (2^64)]
          exact (Nat.mod_add_div t.val (2^64)).symm
        have hws : W result s.val = 0 := hwords s.val (le_refl _) hslt
        rw [hws] at hv1
        have hpow : 2^(64 * s'.val) = 2^(64 * s.val) * 2^64 := by
          rw [hs'val]
          have : 64 * (s.val + 1) = 64 * s.val + 64 := by ring
          rw [this, pow_add]
        have hlowx : low x s'.val = low x s.val + W x s.val * 2^(64 * s.val) := by
          rw [hs'val]; exact low_succ x s.val
        have hlowy : low y s'.val = low y s.val + W y s.val * 2^(64 * s.val) := by
          rw [hs'val]; exact low_succ y s.val
        rw [hpow, hlowx, hlowy]
        have htP : t.val * 2^(64 * s.val) =
            lo'.val * 2^(64 * s.val) + carry1'.val * (2^(64 * s.val) * 2^64) := by
          rw [hdecomp]; ring
        have htP2 : t.val * 2^(64 * s.val) =
            W x s.val * 2^(64 * s.val) + W y s.val * 2^(64 * s.val) +
              carry.val * 2^(64 * s.val) := by
          rw [htval2]; ring
        omega
      · show carry1'.val ≤ 1
        rw [hcarry1'val]
        have htbound : t.val < 2^65 := by
          rw [htval2]
          have h1 := w_bound x s.val
          have h2 := w_bound y s.val
          omega
        omega
    · -- none: s = 4
      rw [num_words_val] at hsge
      have hsval : s.val = 4 := by omega
      have hr2 : r = ControlFlow.done result := (Result.ok_injective hr).symm
      subst hr2
      rw [hsval] at heq
      rw [low_four, low_four] at heq
      have hbound := v_bound result
      norm_num at heq
      change B030.v result + carry.val * 2^256 = B030.v x + B030.v y at heq
      show B030.v result = (B030.v x + B030.v y) % 2^256
      omega
  · -- initial invariant
    refine ⟨0#usize, rfl, by simp, ?_, ?_, by simp⟩
    · intro i _ hi
      exact words_zero_of_v_zero r0 hr0v0 i hi
    · simp [hr0v0, low]

-- U256 sub: x + carry * 2^256 = y + z for some carry ≤ 1.
theorem sub256_inv {x y z : U}
    (h : math.u256_math.U256Muldiv.sub x y = ok z) :
    ∃ c : Nat, c ≤ 1 ∧ V x + c * 2^256 = V y + V z := by
  obtain ⟨r0, hr0, hr0v⟩ := new_eq 0#u128 0#u128
  have hr0v0 : V r0 = 0 := by simpa using hr0v
  unfold math.u256_math.U256Muldiv.sub at h
  obtain ⟨result0, hresult0, h⟩ := bind_ok_inv h
  rw [hr0] at hresult0
  have hresult0eq : r0 = result0 := Result.ok_injective hresult0
  subst hresult0eq
  unfold math.u256_math.U256Muldiv.sub_loop at h
  apply loop_ok
    (fun st : core.ops.range.Range Std.Usize × U × Std.U64 =>
      math.u256_math.U256Muldiv.sub_loop.body x y st.1 st.2.1 st.2.2)
    (fun st : core.ops.range.Range Std.Usize × U × Std.U64 =>
      ∃ s : Std.Usize, st.1 = ⟨s, math.u256_math.NUM_WORDS⟩ ∧ s.val ≤ 4 ∧
        (∀ i, s.val ≤ i → i < 4 → W st.2.1 i = 0) ∧
        low x s.val + st.2.2.val * 2^(64 * s.val) = low y s.val + V st.2.1 ∧
        st.2.2.val ≤ 1)
    (fun z : U => ∃ c : Nat, c ≤ 1 ∧ V x + c * 2^256 = V y + V z)
    (fun st : core.ops.range.Range Std.Usize × U × Std.U64 =>
      4 - st.1.start.val)
    _ _ _ z h
  · rintro ⟨iter, result, carry⟩ ⟨s, rfl, hs4, hwords, heq, hcarry⟩ r hr
    dsimp only at hwords heq hcarry
    unfold math.u256_math.U256Muldiv.sub_loop.body at hr
    obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := bind_ok_inv hr
    rcases fwd_next_inv hnext with
      ⟨hslt, rfl, s', hs'val, rfl⟩ | ⟨hsge, rfl, rfl⟩
    · rw [num_words_val] at hslt
      obtain ⟨xw, hxw, hr⟩ := bind_ok_inv hr
      obtain ⟨xw', hxw', hxw'val⟩ := get_word_eq x s hslt
      rw [hxw'] at hxw
      have hxweq : xw' = xw := Result.ok_injective hxw
      subst hxweq
      obtain ⟨yw, hyw, hr⟩ := bind_ok_inv hr
      obtain ⟨yw', hyw', hyw'val⟩ := get_word_eq y s hslt
      rw [hyw'] at hyw
      have hyweq : yw' = yw := Result.ok_injective hyw
      subst hyweq
      obtain ⟨⟨t0, of0⟩, ht0, hr⟩ := bind_ok_inv hr
      simp only [lift] at ht0
      have ht0eq : (t0, of0) = UScalar.overflowing_sub xw' yw' :=
        (Result.ok_injective ht0).symm
      obtain ⟨⟨t1, of1⟩, ht1, hr⟩ := bind_ok_inv hr
      simp only [lift] at ht1
      have ht1eq : (t1, of1) = UScalar.overflowing_sub t0 carry :=
        (Result.ok_injective ht1).symm
      obtain ⟨result1, hresult1, hr⟩ := bind_ok_inv hr
      obtain ⟨result1', hresult1', hwords1, hv1⟩ := update_word_eq result s hslt t1
      rw [hresult1'] at hresult1
      have hresult1eq : result1' = result1 := Result.ok_injective hresult1
      subst hresult1eq
      -- word equation: W x s + carry' * 2^64 = W y s + carry + t1
      have hspec0 := UScalar.overflowing_sub_eq xw' yw'
      rw [← ht0eq] at hspec0
      have hspec1 := UScalar.overflowing_sub_eq t0 carry
      rw [← ht1eq] at hspec1
      have hsize : UScalar.size UScalarTy.U64 = 2^64 := by scalar_tac
      rw [hsize] at hspec0 hspec1
      rw [hxw'val, hyw'val] at hspec0
      dsimp only at hspec0 hspec1
      by_cases hof0 : of0 = true
      · rw [if_pos hof0] at hr
        have hr2 : r = ControlFlow.cont
            (⟨s', math.u256_math.NUM_WORDS⟩, result1', 1#u64) :=
          (Result.ok_injective hr).symm
        subst hr2
        have hword : W x s.val + 1 * 2^64 = W y s.val + carry.val + t1.val := by
          have hxwlt : W x s.val < W y s.val := by
            by_contra hge
            rw [if_neg hge] at hspec0
            rw [hspec0.2] at hof0
            simp at hof0
          rw [if_pos hxwlt] at hspec0
          have ht0ge : carry.val ≤ t0.val := by
            have h1 := w_bound x s.val
            have h2 := w_bound y s.val
            omega
          rw [if_neg (by omega : ¬ t0.val < carry.val)] at hspec1
          omega
        refine ⟨⟨s', rfl, by omega, ?_, ?_, by show (1#u64).val ≤ 1; decide⟩,
          by show 4 - s'.val < 4 - s.val; omega⟩
        · intro j hj hj4
          show W result1' j = 0
          rw [hwords1 j hj4]
          rw [if_neg (by omega : j ≠ s.val)]
          exact hwords j (by omega) hj4
        · show low x s'.val + (1#u64).val * 2^(64 * s'.val) =
            low y s'.val + V result1'
          have hws : W result s.val = 0 := hwords s.val (le_refl _) hslt
          rw [hws] at hv1
          have hpow : 2^(64 * s'.val) = 2^(64 * s.val) * 2^64 := by
            rw [hs'val]
            have h64 : 64 * (s.val + 1) = 64 * s.val + 64 := by ring
            rw [h64, pow_add]
          have hlowx : low x s'.val = low x s.val + W x s.val * 2^(64 * s.val) := by
            rw [hs'val]; exact low_succ x s.val
          have hlowy : low y s'.val = low y s.val + W y s.val * 2^(64 * s.val) := by
            rw [hs'val]; exact low_succ y s.val
          rw [hpow, hlowx, hlowy]
          have hwordP : (W x s.val + 1 * 2^64) * 2^(64 * s.val) =
              (W y s.val + carry.val + t1.val) * 2^(64 * s.val) := by
            rw [hword]
          have h1v : (1#u64).val = 1 := rfl
          rw [h1v]
          nlinarith [heq, hv1, hwordP]

      · have hof0f : of0 = false := by
          cases of0 with
          | true => exact absurd rfl hof0
          | false => rfl
        rw [if_neg (by simp [hof0f])] at hr
        by_cases hof1 : of1 = true
        · rw [if_pos hof1] at hr
          have hr2 : r = ControlFlow.cont
              (⟨s', math.u256_math.NUM_WORDS⟩, result1', 1#u64) :=
            (Result.ok_injective hr).symm
          subst hr2
          have hword : W x s.val + 1 * 2^64 = W y s.val + carry.val + t1.val := by
            have hxwge : ¬ W x s.val < W y s.val := by
              intro hlt
              rw [if_pos hlt] at hspec0
              rw [hspec0.2] at hof0f
              simp at hof0f
            rw [if_neg hxwge] at hspec0
            have ht0lt : t0.val < carry.val := by
              by_contra hge
              rw [if_neg hge] at hspec1
              rw [hspec1.2] at hof1
              simp at hof1
            rw [if_pos ht0lt] at hspec1
            omega
          refine ⟨⟨s', rfl, by omega, ?_, ?_, by show (1#u64).val ≤ 1; decide⟩,
            by show 4 - s'.val < 4 - s.val; omega⟩
          · intro j hj hj4
            show W result1' j = 0
            rw [hwords1 j hj4]
            rw [if_neg (by omega : j ≠ s.val)]
            exact hwords j (by omega) hj4
          · show low x s'.val + (1#u64).val * 2^(64 * s'.val) =
              low y s'.val + V result1'
            have hws : W result s.val = 0 := hwords s.val (le_refl _) hslt
            rw [hws] at hv1
            have hpow : 2^(64 * s'.val) = 2^(64 * s.val) * 2^64 := by
              rw [hs'val]
              have h64 : 64 * (s.val + 1) = 64 * s.val + 64 := by ring
              rw [h64, pow_add]
            have hlowx : low x s'.val = low x s.val + W x s.val * 2^(64 * s.val) := by
              rw [hs'val]; exact low_succ x s.val
            have hlowy : low y s'.val = low y s.val + W y s.val * 2^(64 * s.val) := by
              rw [hs'val]; exact low_succ y s.val
            rw [hpow, hlowx, hlowy]
            have hwordP : (W x s.val + 1 * 2^64) * 2^(64 * s.val) =
                (W y s.val + carry.val + t1.val) * 2^(64 * s.val) := by
              rw [hword]
            have h1v : (1#u64).val = 1 := rfl
            rw [h1v]
            nlinarith [heq, hv1, hwordP]

        · have hof1f : of1 = false := by
            cases of1 with
            | true => exact absurd rfl hof1
            | false => rfl
          rw [if_neg (by simp [hof1f])] at hr
          have hr2 : r = ControlFlow.cont
              (⟨s', math.u256_math.NUM_WORDS⟩, result1', 0#u64) :=
            (Result.ok_injective hr).symm
          subst hr2
          have hword : W x s.val + 0 * 2^64 = W y s.val + carry.val + t1.val := by
            have hxwge : ¬ W x s.val < W y s.val := by
              intro hlt
              rw [if_pos hlt] at hspec0
              rw [hspec0.2] at hof0f
              simp at hof0f
            rw [if_neg hxwge] at hspec0
            have ht0ge : ¬ t0.val < carry.val := by
              intro hlt
              rw [if_pos hlt] at hspec1
              rw [hspec1.2] at hof1f
              simp at hof1f
            rw [if_neg ht0ge] at hspec1
            omega
          refine ⟨⟨s', rfl, by omega, ?_, ?_, by show (0#u64).val ≤ 1; decide⟩,
            by show 4 - s'.val < 4 - s.val; omega⟩
          · intro j hj hj4
            show W result1' j = 0
            rw [hwords1 j hj4]
            rw [if_neg (by omega : j ≠ s.val)]
            exact hwords j (by omega) hj4
          · show low x s'.val + (0#u64).val * 2^(64 * s'.val) =
              low y s'.val + V result1'
            have hws : W result s.val = 0 := hwords s.val (le_refl _) hslt
            rw [hws] at hv1
            have hpow : 2^(64 * s'.val) = 2^(64 * s.val) * 2^64 := by
              rw [hs'val]
              have h64 : 64 * (s.val + 1) = 64 * s.val + 64 := by ring
              rw [h64, pow_add]
            have hlowx : low x s'.val = low x s.val + W x s.val * 2^(64 * s.val) := by
              rw [hs'val]; exact low_succ x s.val
            have hlowy : low y s'.val = low y s.val + W y s.val * 2^(64 * s.val) := by
              rw [hs'val]; exact low_succ y s.val
            rw [hpow, hlowx, hlowy]
            have hwordP : (W x s.val + 0 * 2^64) * 2^(64 * s.val) =
                (W y s.val + carry.val + t1.val) * 2^(64 * s.val) := by
              rw [hword]
            have h0v : (0#u64).val = 0 := rfl
            rw [h0v]
            nlinarith [heq, hv1, hwordP]

    · rw [num_words_val] at hsge
      have hsval : s.val = 4 := by omega
      have hr2 : r = ControlFlow.done result := (Result.ok_injective hr).symm
      subst hr2
      refine ⟨carry.val, hcarry, ?_⟩
      rw [hsval] at heq
      rw [low_four, low_four] at heq
      norm_num at heq
      change V x + carry.val * 2^256 = V y + V result at heq
      exact heq
  · refine ⟨0#usize, rfl, by simp, ?_, ?_, by simp⟩
    · intro i _ hi
      exact words_zero_of_v_zero r0 hr0v0 i hi
    · simp [hr0v0, low]

-- U256 lte: boolean is exactly value ≤.
theorem lte256_inv {x y : U} {b : Bool}
    (h : math.u256_math.U256Muldiv.lte x y = ok b) :
    b = true ↔ V x ≤ V y := by
  unfold math.u256_math.U256Muldiv.lte at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv h
  simp only [lift] at hs
  have hs2 : s = Array.to_slice x.items := (Result.ok_injective hs).symm
  subst hs2
  have hlen : x.items.val.length = 4 := by simpa using x.items.property
  obtain ⟨iter, hiter, h⟩ := bind_ok_inv h
  have hiter2 : iter = ⟨⟨0#usize, 4#usize⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, Slice.len,
      Array.to_slice, hlen] at hiter
    exact hiter.symm
  subst hiter2
  unfold math.u256_math.U256Muldiv.lte_loop at h
  apply loop_ok
    (fun iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) =>
      math.u256_math.U256Muldiv.lte_loop.body x.items y iter)
    (fun iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) =>
      ∃ e : Std.Usize, iter = ⟨⟨0#usize, e⟩⟩ ∧ e.val ≤ 4 ∧
        ∀ i, e.val ≤ i → i < 4 → W x i = W y i)
    (fun b : Bool => b = true ↔ V x ≤ V y)
    (fun iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) =>
      iter.iter.end.val)
    _ _ _ b h
  · rintro iter ⟨e, rfl, he4, heq⟩ r hr
    unfold math.u256_math.U256Muldiv.lte_loop.body at hr
    obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := bind_ok_inv hr
    rcases rev_next_inv hnext with
      ⟨helt, e', he'val, rfl, rfl⟩ | ⟨hege, rfl, rfl⟩
    · -- some e'
      have he'lt : e'.val < 4 := by simp at helt; omega
      obtain ⟨xw, hxw, hr⟩ := bind_ok_inv hr
      have hxwval : xw.val = W x e'.val := index_word_inv he'lt hxw
      obtain ⟨yw, hyw, hr⟩ := bind_ok_inv hr
      obtain ⟨yw', hyw', hyw'val⟩ := get_word_eq y e' he'lt
      unfold math.u256_math.U256Muldiv.get_word at hyw'
      rw [hyw'] at hyw
      have hyweq : yw' = yw := Result.ok_injective hyw
      subst hyweq
      obtain ⟨ord, hord, hr⟩ := bind_ok_inv hr
      simp only [lift] at hord
      have hordeq : ord = compare xw.val yw'.val := (Result.ok_injective hord).symm
      subst hordeq
      have hwords_bound := w_bound x 0
      have hwords_bound1 := w_bound x 1
      have hwords_bound2 := w_bound x 2
      have hwords_bound3 := w_bound x 3
      have hwords_boundy := w_bound y 0
      have hwords_boundy1 := w_bound y 1
      have hwords_boundy2 := w_bound y 2
      have hwords_boundy3 := w_bound y 3
      cases hcmp : compare xw.val yw'.val with
      | lt =>
        rw [hcmp] at hr
        have hr2 : r = ControlFlow.done true := (Result.ok_injective hr).symm
        subst hr2
        have hlt : W x e'.val < W y e'.val := by
          have h1 : xw.val < yw'.val := by
            have h2 := compare_lt_iff_lt.mp hcmp
            exact h2
          omega
        constructor
        · intro _
          rw [v_eq_w, v_eq_w]
          have hcases : e'.val = 0 ∨ e'.val = 1 ∨ e'.val = 2 ∨ e'.val = 3 := by omega
          rcases hcases with hc | hc | hc | hc
          · rw [hc] at hlt
            have hhi1 := heq 1 (by omega) (by omega)
            have hhi2 := heq 2 (by omega) (by omega)
            have hhi3 := heq 3 (by omega) (by omega)
            omega
          · rw [hc] at hlt
            have hhi2 := heq 2 (by omega) (by omega)
            have hhi3 := heq 3 (by omega) (by omega)
            omega
          · rw [hc] at hlt
            have hhi3 := heq 3 (by omega) (by omega)
            omega
          · rw [hc] at hlt
            omega
        · intro _; rfl
      | eq =>
        rw [hcmp] at hr
        have hr2 : r = ControlFlow.cont ⟨⟨0#usize, e'⟩⟩ :=
          (Result.ok_injective hr).symm
        subst hr2
        have heqw : W x e'.val = W y e'.val := by
          have h1 : xw.val = yw'.val := by
            have h2 := compare_eq_iff_eq.mp hcmp
            exact h2
          omega
        refine ⟨⟨e', rfl, by omega, ?_⟩, by simp; omega⟩
        intro i hi hi4
        by_cases hie : i = e'.val
        · subst hie; exact heqw
        · exact heq i (by omega) hi4
      | gt =>
        rw [hcmp] at hr
        have hr2 : r = ControlFlow.done false := (Result.ok_injective hr).symm
        subst hr2
        have hgt : W y e'.val < W x e'.val := by
          have h1 : yw'.val < xw.val := by
            have h2 := compare_gt_iff_gt.mp hcmp
            exact h2
          omega
        constructor
        · intro hcontra; simp at hcontra
        · intro hle
          rw [v_eq_w, v_eq_w] at hle
          have hcases : e'.val = 0 ∨ e'.val = 1 ∨ e'.val = 2 ∨ e'.val = 3 := by omega
          rcases hcases with hc | hc | hc | hc
          · rw [hc] at hgt
            have hhi1 := heq 1 (by omega) (by omega)
            have hhi2 := heq 2 (by omega) (by omega)
            have hhi3 := heq 3 (by omega) (by omega)
            omega
          · rw [hc] at hgt
            have hhi2 := heq 2 (by omega) (by omega)
            have hhi3 := heq 3 (by omega) (by omega)
            omega
          · rw [hc] at hgt
            have hhi3 := heq 3 (by omega) (by omega)
            omega
          · rw [hc] at hgt
            omega
    · -- none: e = 0
      have heval : e.val = 0 := by simp at hege; omega
      have hr2 : r = ControlFlow.done true := (Result.ok_injective hr).symm
      subst hr2
      have hveq : V x = V y := by
        apply v_eq_of_words_eq
        intro i hi
        exact heq i (by omega) hi
      constructor
      · intro _; omega
      · intro _; rfl
  · refine ⟨4#usize, rfl, by decide, ?_⟩
    intro i hi hi4; simp at hi; omega

-- U256 is_zero.
theorem is_zero_inv {x : U} {b : Bool}
    (h : math.u256_math.U256Muldiv.is_zero x = ok b) :
    b = true ↔ V x = 0 := by
  unfold math.u256_math.U256Muldiv.is_zero at h
  unfold math.u256_math.U256Muldiv.is_zero_loop at h
  apply loop_ok
    (fun iter : core.ops.range.Range Std.Usize =>
      math.u256_math.U256Muldiv.is_zero_loop.body x iter)
    (fun iter : core.ops.range.Range Std.Usize =>
      ∃ s : Std.Usize, iter = ⟨s, math.u256_math.NUM_WORDS⟩ ∧ s.val ≤ 4 ∧
        ∀ i, i < s.val → W x i = 0)
    (fun b : Bool => b = true ↔ V x = 0)
    (fun iter : core.ops.range.Range Std.Usize => 4 - iter.start.val)
    _ _ _ b h
  · rintro iter ⟨s, rfl, hs4, hzero⟩ r hr
    unfold math.u256_math.U256Muldiv.is_zero_loop.body at hr
    obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := bind_ok_inv hr
    rcases fwd_next_inv hnext with
      ⟨hslt, rfl, s', hs'val, rfl⟩ | ⟨hsge, rfl, rfl⟩
    · rw [num_words_val] at hslt
      obtain ⟨xw, hxw, hr⟩ := bind_ok_inv hr
      have hxwval : xw.val = W x s.val := index_word_inv hslt hxw
      by_cases hne : xw = 0#u64
      · simp [hne] at hr
        have hxw0 : xw.val = 0 := by rw [hne]; rfl
        have hr2 : r = ControlFlow.cont ⟨s', math.u256_math.NUM_WORDS⟩ := hr.symm
        subst hr2
        refine ⟨⟨s', rfl, by omega, ?_⟩, by show 4 - s'.val < 4 - s.val; omega⟩
        intro i hi
        by_cases his : i = s.val
        · subst his; omega
        · exact hzero i (by omega)
      · simp [hne] at hr
        have hxw0 : xw.val ≠ 0 := by
          intro hv0
          apply hne
          apply UScalar.eq_of_val_eq
          simp [hv0]
        have hr2 : r = ControlFlow.done false := hr.symm
        subst hr2
        constructor
        · intro hcontra; simp at hcontra
        · intro hv0
          have h1 := words_zero_of_v_zero x hv0 s.val hslt
          omega
    · rw [num_words_val] at hsge
      have hsval : s.val = 4 := by omega
      have hr2 : r = ControlFlow.done true := (Result.ok_injective hr).symm
      subst hr2
      have hv0 : V x = 0 := by
        apply v_eq_zero_of_zero_above
        intro i _ hi
        exact hzero i (by omega)
      constructor
      · intro _; exact hv0
      · intro _; rfl
  · refine ⟨0#usize, rfl, by simp, ?_⟩
    intro i hi; simp at hi

theorem shift_word_left_inv {x z : U}
    (h : math.u256_math.U256Muldiv.shift_word_left x = ok z) :
    W z 0 = 0 ∧ ∀ j, 1 ≤ j → j < 4 → W z j = W x (j - 1) := by
  obtain ⟨r0, hr0, hr0v⟩ := new_eq 0#u128 0#u128
  have hr0v0 : V r0 = 0 := by simpa using hr0v
  unfold math.u256_math.U256Muldiv.shift_word_left at h
  obtain ⟨result0, hresult0, h⟩ := bind_ok_inv h
  rw [hr0] at hresult0
  have hresult0eq : r0 = result0 := Result.ok_injective hresult0
  subst hresult0eq
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨-, hival⟩ := sub_ok hi
  rw [num_words_val] at hival
  simp at hival
  obtain ⟨iter, hiter, h⟩ := bind_ok_inv h
  have hiter2 : iter = ⟨⟨0#usize, i⟩⟩ := by
    simp [core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default] at hiter
    exact hiter.symm
  subst hiter2
  unfold math.u256_math.U256Muldiv.shift_word_left_loop at h
  apply loop_ok
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) × U =>
      math.u256_math.U256Muldiv.shift_word_left_loop.body x st.1 st.2)
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) × U =>
      ∃ e : Std.Usize, st.1 = ⟨⟨0#usize, e⟩⟩ ∧ e.val ≤ 3 ∧ W st.2 0 = 0 ∧
        ∀ j, e.val < j → j < 4 → W st.2 j = W x (j - 1))
    (fun z : U => W z 0 = 0 ∧ ∀ j, 1 ≤ j → j < 4 → W z j = W x (j - 1))
    (fun st : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) × U =>
      st.1.iter.end.val)
    _ _ _ z h
  · rintro ⟨iter, result⟩ ⟨e, rfl, he3, hw0, hwords⟩ r hr
    dsimp only at hw0 hwords
    unfold math.u256_math.U256Muldiv.shift_word_left_loop.body at hr
    obtain ⟨⟨o, iter1⟩, hnext, hr⟩ := bind_ok_inv hr
    rcases rev_next_inv hnext with
      ⟨helt, e', he'val, rfl, rfl⟩ | ⟨hege, rfl, rfl⟩
    · have he'lt : e'.val < 3 := by simp at helt; omega
      obtain ⟨xw, hxw, hr⟩ := bind_ok_inv hr
      have hxwval : xw.val = W x e'.val := index_word_inv (by omega) hxw
      obtain ⟨i2, hi2, hr⟩ := bind_ok_inv hr
      obtain ⟨hi2val, -⟩ := add_ok hi2
      change i2.val = e'.val + 1 at hi2val
      obtain ⟨arr, harr, hr⟩ := bind_ok_inv hr
      dsimp only at harr hr
      have hlenr : result.items.val.length = 4 := by
        simpa using result.items.property
      obtain ⟨arr', harr', harrval⟩ := spec_ok_exists
        (Array.update_spec result.items i2 xw (by simp [hlenr]; omega))
      rw [harr'] at harr
      have harreq : arr' = arr := Result.ok_injective harr
      subst harreq
      have hwords1 : ∀ j, j < 4 → W (⟨arr'⟩ : U) j =
          if j = i2.val then xw.val else W result j := by
        intro j hj
        have hval : arr'.val = result.items.val.set i2.val xw := by
          rw [harrval]; simp
        simp only [B030.w]
        rw [hval]
        by_cases hji : j = i2.val
        · subst hji
          simp [List.getElem!_eq_getElem?_getD, hlenr, show i2.val < 4 by omega]
        · simp [List.getElem!_eq_getElem?_getD, hlenr, hj, hji,
            List.getElem?_set_ne (Ne.symm hji)]
      have hr2 : r = ControlFlow.cont (⟨⟨0#usize, e'⟩⟩, (⟨arr'⟩ : U)) :=
        (Result.ok_injective hr).symm
      subst hr2
      refine ⟨⟨e', rfl, by omega, ?_, ?_⟩, by simp; omega⟩
      · show W (⟨arr'⟩ : U) 0 = 0
        rw [hwords1 0 (by omega)]
        rw [if_neg (by omega : ¬ (0 = i2.val))]
        exact hw0
      · intro j hj hj4
        show W (⟨arr'⟩ : U) j = W x (j - 1)
        rw [hwords1 j hj4]
        by_cases hji : j = i2.val
        · rw [if_pos hji, hxwval]
          congr 1
          omega
        · rw [if_neg hji]
          exact hwords j (by omega) hj4
    · have heval : e.val = 0 := by simp at hege; omega
      have hr2 : r = ControlFlow.done result := (Result.ok_injective hr).symm
      subst hr2
      refine ⟨hw0, ?_⟩
      intro j hj hj4
      exact hwords j (by omega) hj4
  · refine ⟨i, rfl, by omega, ?_, ?_⟩
    · exact words_zero_of_v_zero r0 hr0v0 0 (by omega)
    · intro j hj hj4
      have h1 := words_zero_of_v_zero r0 hr0v0 j hj4
      have h2 : W x (j - 1) = 0 := by
        -- j > i.val = 3 and j < 4 is impossible
        omega
      omega

theorem checked_shift_word_left_inv {x z : U}
    (h : math.u256_math.U256Muldiv.checked_shift_word_left x = ok (some z)) :
    W x 3 = 0 ∧ V z = V x * 2^64 := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_mk x
  have hlast : W (mk a b c d) 3 = d.val := rfl
  unfold math.u256_math.U256Muldiv.checked_shift_word_left at h
  obtain ⟨s, hs, h⟩ := bind_ok_inv h
  simp only [lift] at hs
  have hs2 : s = Array.to_slice (mk a b c d).items := (Result.ok_injective hs).symm
  subst hs2
  obtain ⟨last, hlast2, h⟩ := bind_ok_inv h
  have hlast3 : last = some d := by
    simp [core.slice.Slice.last, Array.to_slice, mk] at hlast2
    exact hlast2.symm
  subst hlast3
  dsimp only at h
  by_cases hd : d.val = 0
  · have hd2 : ¬ d > 0#u64 := by simp [hd]
    rw [if_neg hd2] at h
    obtain ⟨um, hum, h⟩ := bind_ok_inv h
    have hum2 : um = z := by simpa using Result.ok_injective h
    subst hum2
    obtain ⟨hz0, hzwords⟩ := shift_word_left_inv hum
    constructor
    · rw [hlast]; exact hd
    · rw [v_eq_w, v_eq_w, hz0, hzwords 1 (by omega) (by omega),
        hzwords 2 (by omega) (by omega), hzwords 3 (by omega) (by omega)]
      rw [hlast, hd]
      ring
  · have hd2 : d > 0#u64 := by
      show (0#u64).val < d.val; simp; omega
    rw [if_pos hd2] at h
    simp at h

-- mul_u256 exact value.
theorem mul256_inv {a b : Std.U128} {z : U}
    (h : math.u256_math.mul_u256 a b = ok z) :
    V z = a.val * b.val := by
  unfold math.u256_math.mul_u256 at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  obtain ⟨i', hi', hival⟩ := lo_u128_eq a
  rw [hi'] at hi; have : i' = i := Result.ok_injective hi; subst this
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
  obtain ⟨i1', hi1', hi1val⟩ := lo_u128_eq b
  rw [hi1'] at hi1; have : i1' = i1 := Result.ok_injective hi1; subst this
  obtain ⟨c0, hc0, h⟩ := bind_ok_inv h
  obtain ⟨hc0val, -⟩ := mul_ok hc0
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i2', hi2', hi2val⟩ := hi_u128_eq b
  rw [hi2'] at hi2; have : i2' = i2 := Result.ok_injective hi2; subst this
  obtain ⟨a1, ha1, h⟩ := bind_ok_inv h
  obtain ⟨ha1val, -⟩ := mul_ok ha1
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨i3', hi3', hi3val⟩ := hi_u128_eq a
  rw [hi3'] at hi3; have : i3' = i3 := Result.ok_injective hi3; subst this
  obtain ⟨b0, hb0, h⟩ := bind_ok_inv h
  obtain ⟨hb0val, -⟩ := mul_ok hb0
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨i4', hi4', hi4val⟩ := hi_u128_eq c0
  rw [hi4'] at hi4; have : i4' = i4 := Result.ok_injective hi4; subst this
  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
  obtain ⟨i5', hi5', hi5val⟩ := lo_u128_eq a1
  rw [hi5'] at hi5; have : i5' = i5 := Result.ok_injective hi5; subst this
  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
  obtain ⟨hi6val, -⟩ := add_ok hi6
  obtain ⟨i7, hi7, h⟩ := bind_ok_inv h
  obtain ⟨i7', hi7', hi7val⟩ := lo_u128_eq b0
  rw [hi7'] at hi7; have : i7' = i7 := Result.ok_injective hi7; subst this
  obtain ⟨c1, hc1, h⟩ := bind_ok_inv h
  obtain ⟨hc1val, -⟩ := add_ok hc1
  obtain ⟨i8, hi8, h⟩ := bind_ok_inv h
  obtain ⟨i8', hi8', hi8val⟩ := lo_eq c1
  rw [hi8'] at hi8; have : i8' = i8 := Result.ok_injective hi8; subst this
  obtain ⟨i9, hi9, h⟩ := bind_ok_inv h
  obtain ⟨i9', hi9', hi9val⟩ := lo_eq c0
  rw [hi9'] at hi9; have : i9' = i9 := Result.ok_injective hi9; subst this
  obtain ⟨c01, hc01, h⟩ := bind_ok_inv h
  obtain ⟨c01', hc01', hc01val⟩ := hi_lo_eq i8' i9'
  rw [hc01'] at hc01; have : c01' = c01 := Result.ok_injective hc01; subst this
  obtain ⟨i10, hi10, h⟩ := bind_ok_inv h
  obtain ⟨hi10val, -⟩ := mul_ok hi10
  obtain ⟨i11, hi11, h⟩ := bind_ok_inv h
  obtain ⟨i11', hi11', hi11val⟩ := hi_u128_eq c1
  rw [hi11'] at hi11; have : i11' = i11 := Result.ok_injective hi11; subst this
  obtain ⟨i12, hi12, h⟩ := bind_ok_inv h
  obtain ⟨hi12val, -⟩ := add_ok hi12
  obtain ⟨i13, hi13, h⟩ := bind_ok_inv h
  obtain ⟨i13', hi13', hi13val⟩ := hi_u128_eq a1
  rw [hi13'] at hi13; have : i13' = i13 := Result.ok_injective hi13; subst this
  obtain ⟨i14, hi14, h⟩ := bind_ok_inv h
  obtain ⟨hi14val, -⟩ := add_ok hi14
  obtain ⟨i15, hi15, h⟩ := bind_ok_inv h
  obtain ⟨i15', hi15', hi15val⟩ := hi_u128_eq b0
  rw [hi15'] at hi15; have : i15' = i15 := Result.ok_injective hi15; subst this
  obtain ⟨c11, hc11, h⟩ := bind_ok_inv h
  obtain ⟨hc11val, -⟩ := add_ok hc11
  obtain ⟨z', hz', hz'val⟩ := new_eq c11 c01'
  rw [hz'] at h; have : z' = z := Result.ok_injective h; subst this
  have ha : a.val = i'.val + 2^64 * i3'.val := by
    rw [hival, hi3val]
    exact (Nat.mod_add_div a.val (2^64)).symm
  have hb : b.val = i1'.val + 2^64 * i2'.val := by
    rw [hi1val, hi2val]
    exact (Nat.mod_add_div b.val (2^64)).symm
  have hc0d : c0.val = i9'.val + 2^64 * i4'.val := by
    rw [hi9val, hi4val]
    exact (Nat.mod_add_div c0.val (2^64)).symm
  have ha1d : a1.val = i5'.val + 2^64 * i13'.val := by
    rw [hi5val, hi13val]
    exact (Nat.mod_add_div a1.val (2^64)).symm
  have hb0d : b0.val = i7'.val + 2^64 * i15'.val := by
    rw [hi7val, hi15val]
    exact (Nat.mod_add_div b0.val (2^64)).symm
  have hc1d : c1.val = i8'.val + 2^64 * i11'.val := by
    rw [hi8val, hi11val]
    exact (Nat.mod_add_div c1.val (2^64)).symm
  nlinarith [ha, hb, hc0val, ha1val, hb0val, hc0d, ha1d, hb0d, hc1d,
    hi6val, hc1val, hc01val, hi10val, hi12val, hi14val, hc11val, hz'val]

-- try_into_u128 Ok inversion.
theorem try_into_u128_inv {x : U} {z : Std.U128}
    (h : math.u256_math.U256Muldiv.try_into_u128 x =
      ok (core.result.Result.Ok z)) :
    z.val = V x ∧ V x < 2^128 := by
  have horig := h
  obtain ⟨k, hk, hk4, hkzero, hkne⟩ := num_words_spec x
  unfold math.u256_math.U256Muldiv.try_into_u128 at h
  obtain ⟨k', hk', h⟩ := bind_ok_inv h
  rw [hk] at hk'
  have hkk : k = k' := Result.ok_injective hk'
  subst hkk
  by_cases hk2 : k.val > 2
  · have hcond : k > 2#usize := by
      show (2#usize).val < k.val; simp; omega
    rw [if_pos hcond] at h
    simp at h
  · have hw2 : W x 2 = 0 := hkzero 2 (by omega) (by omega)
    have hw3 : W x 3 = 0 := hkzero 3 (by omega) (by omega)
    obtain ⟨z', hz', hz'val⟩ := try_into_u128_spec x hw2 hw3
    rw [hz'] at horig
    have hzz : z' = z := by
      have h1 := Result.ok_injective horig
      exact core.result.Result.Ok.inj h1
    subst hzz
    exact ⟨hz'val, by rw [← hz'val]; exact u128_bound z'⟩

-- try_into_u128 Err gives value at least 2^128.
theorem try_into_u128_err_inv {x : U} {e : errors.ErrorCode}
    (h : math.u256_math.U256Muldiv.try_into_u128 x =
      ok (core.result.Result.Err e)) :
    2^128 ≤ V x := by
  obtain ⟨k, hk, hk4, hkzero, hkne⟩ := num_words_spec x
  by_cases hk2 : k.val > 2
  · have hkne0 : W x (k.val - 1) ≠ 0 := by
      rcases hkne with h0 | hne
      · omega
      · exact hne
    have hpow := pow_le_v_of_word_ne x k.val (by omega) hk4 hkne0
    have hcases : k.val = 3 ∨ k.val = 4 := by omega
    rcases hcases with hc | hc <;> rw [hc] at hpow <;> norm_num at hpow ⊢ <;> omega
  · have hw2 : W x 2 = 0 := hkzero 2 (by omega) (by omega)
    have hw3 : W x 3 = 0 := hkzero 3 (by omega) (by omega)
    obtain ⟨z', hz', -⟩ := try_into_u128_spec x hw2 hw3
    rw [hz'] at h
    simp at h

-- div_round_up_if_u256 exact ceil/floor characterisation.
theorem div_ru_u256_inv {n d : U} (hd : 0 < V d) {ru : Bool} {z : Std.U128}
    (h : math.bit_math.div_round_up_if_u256 n d ru =
      ok (core.result.Result.Ok z)) :
    if ru then V n ≤ z.val * V d ∧ (z.val = 0 ∨ (z.val - 1) * V d < V n)
    else z.val * V d ≤ V n ∧ V n < (z.val + 1) * V d := by
  unfold math.bit_math.div_round_up_if_u256 at h
  obtain ⟨⟨q, r⟩, hdiv, h⟩ := bind_ok_inv h
  obtain ⟨hqv, hrv⟩ := div_spec n d ru q r hdiv
  obtain ⟨res, hres, h⟩ := bind_ok_inv h
  obtain ⟨hzval, -⟩ := try_into_u128_inv h
  cases ru with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hres ⊢
    have hreseq : q = res := Result.ok_injective hres
    subst hreseq
    apply floor_char hd
    rw [hzval, hqv]
  | true =>
    simp only [if_true] at hres ⊢
    obtain ⟨b, hb, hres⟩ := bind_ok_inv hres
    obtain hbiff := is_zero_inv hb
    cases b with
    | true =>
      rw [if_pos rfl] at hres
      have hreseq : q = res := Result.ok_injective hres
      subst hreseq
      have hmod : V n % V d = 0 := by
        have h1 : V r = 0 := hbiff.mp rfl
        rw [hrv] at h1
        simpa using h1
      apply ceil_char hd
      rw [hzval, hqv, hmod]
      simp
    | false =>
      rw [if_neg (by simp)] at hres
      obtain ⟨um, hum, hres⟩ := bind_ok_inv hres
      obtain ⟨um', hum', hum'val⟩ := new_eq 0#u128 1#u128
      rw [hum'] at hum
      have humeq : um' = um := Result.ok_injective hum
      subst humeq
      have humval : V um' = 1 := by simpa using hum'val
      have hresval := add256_inv hres
      rw [humval] at hresval
      have hmod : V n % V d ≠ 0 := by
        intro hmod0
        have h1 : V r ≠ 0 := by
          intro hr0
          have h2 := hbiff.mpr hr0
          simp at h2
        rw [hrv] at h1
        simp [hmod0] at h1
      have hd2 : 1 < V d := by
        by_contra hle
        have hd1 : V d = 1 := by omega
        rw [hd1, Nat.mod_one] at hmod
        exact hmod rfl
      have hnpos : 0 < V n := by
        by_contra hle
        simp at hle
        rw [hle] at hmod
        simp at hmod
      have hqlt : V q < V n := by
        rw [hqv]
        exact Nat.div_lt_self hnpos hd2
      have hqbound : V q + 1 < 2^256 := by
        have h1 := v_bound n
        omega
      have hz2 : z.val = V n / V d + 1 := by
        rw [hzval, hresval, Nat.mod_eq_of_lt hqbound, hqv]
      apply ceil_char hd
      rw [hz2, if_neg hmod]

-- Delta A core: some R with ceil/floor characterisation; Valid gives
-- R = value, ExceedsMax gives R ≥ 2^64.
theorem delta_a_inv {p0 p1 liq : Std.U128} {ru : Bool}
    {adu : math.token_math.AmountDeltaU64}
    (hlo : 0 < min p0.val p1.val)
    (h : math.token_math.try_get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok adu)) :
    ∃ R : Nat,
      (∀ v : Std.U64, adu = math.token_math.AmountDeltaU64.Valid v →
        R = v.val) ∧
      (∀ e : errors.ErrorCode,
        adu = math.token_math.AmountDeltaU64.ExceedsMax e → 2^64 ≤ R) ∧
      (if ru then
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 ≤
          R * (max p0.val p1.val * min p0.val p1.val) ∧
        (R = 0 ∨ (R - 1) * (max p0.val p1.val * min p0.val p1.val) <
          liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)
      else
        R * (max p0.val p1.val * min p0.val p1.val) ≤
          liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 ∧
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 <
          (R + 1) * (max p0.val p1.val * min p0.val p1.val)) := by
  obtain ⟨a, b, horder, hav, hbv⟩ := order_spec p0 p1
  unfold math.token_math.try_get_amount_delta_a at h
  obtain ⟨⟨lo, hi⟩, hlohi, h⟩ := bind_ok_inv h
  rw [horder] at hlohi
  have hpair : (lo, hi) = (a, b) := (Result.ok_injective hlohi).symm
  obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq lo hi a b).mp hpair
  obtain ⟨diff, hdiff, h⟩ := bind_ok_inv h
  obtain ⟨hdiffle, hdiffval⟩ := sub_ok hdiff
  have hdiffv : diff.val = max p0.val p1.val - min p0.val p1.val := by
    rw [hdiffval, hav, hbv]
  obtain ⟨um, hum, h⟩ := bind_ok_inv h
  have humv : V um = liq.val * diff.val := mul256_inv hum
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  rcases branch_inv hcf with ⟨val, hrval, rfl⟩ | ⟨e, hre, rfl⟩
  · -- r = Ok val, o = some val
    have hov : o = some val := by
      unfold core.option.Option.ok_or at hr
      rw [hrval] at hr
      cases o with
      | none => simp at hr
      | some val' =>
        simp only [] at hr
        have h1 : val' = val := by
          have h2 := Result.ok_injective hr
          exact core.result.Result.Ok.inj h2
        rw [h1]
    rw [hov] at ho
    obtain ⟨-, hvalv⟩ := checked_shift_word_left_inv ho
    have hNv : V val =
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 := by
      rw [hvalv, humv, hdiffv]
    obtain ⟨den, hden, h⟩ := bind_ok_inv h
    have hdenv : V den = max p0.val p1.val * min p0.val p1.val := by
      rw [mul256_inv hden, hav, hbv]
    have hdenpos : 0 < V den := by
      rw [hdenv]
      apply Nat.mul_pos <;> omega
    obtain ⟨⟨q, rem⟩, hdiv, h⟩ := bind_ok_inv h
    obtain ⟨hqv, hremv⟩ := div_spec val den ru q rem hdiv
    obtain ⟨result, hresult, h⟩ := bind_ok_inv h
    -- R0: value before the U64 cap, with ceil/floor characterisation
    obtain ⟨R0, hR0ok, hR0err, hR0char⟩ : ∃ R0 : Nat,
        (∀ result1 : Std.U128, result = core.result.Result.Ok result1 →
          R0 = result1.val) ∧
        (∀ err : errors.ErrorCode, result = core.result.Result.Err err →
          2^128 ≤ R0) ∧
        (if ru then V val ≤ R0 * V den ∧ (R0 = 0 ∨ (R0 - 1) * V den < V val)
         else R0 * V den ≤ V val ∧ V val < (R0 + 1) * V den) := by
      cases ru with
      | false =>
        simp only [Bool.false_eq_true, if_false] at hresult ⊢
        refine ⟨V q, ?_, ?_, ?_⟩
        · intro result1 hres
          rw [hres] at hresult
          exact (try_into_u128_inv hresult).1.symm
        · intro err hres
          rw [hres] at hresult
          exact try_into_u128_err_inv hresult
        · apply floor_char hdenpos
          rw [hqv]
      | true =>
        simp only [if_true] at hresult ⊢
        obtain ⟨b, hb, hresult⟩ := bind_ok_inv hresult
        obtain hbiff := is_zero_inv hb
        cases b with
        | true =>
          rw [if_pos rfl] at hresult
          have hmod : V val % V den = 0 := by
            have h1 : V rem = 0 := hbiff.mp rfl
            rw [hremv] at h1
            simpa using h1
          refine ⟨V q, ?_, ?_, ?_⟩
          · intro result1 hres
            rw [hres] at hresult
            exact (try_into_u128_inv hresult).1.symm
          · intro err hres
            rw [hres] at hresult
            exact try_into_u128_err_inv hresult
          · apply ceil_char hdenpos
            rw [hqv, hmod]
            simp
        | false =>
          rw [if_neg (by simp)] at hresult
          obtain ⟨um1, hum1, hresult⟩ := bind_ok_inv hresult
          obtain ⟨um1', hum1', hum1'val⟩ := new_eq 0#u128 1#u128
          rw [hum1'] at hum1
          have humeq : um1' = um1 := Result.ok_injective hum1
          subst humeq
          have hum1val : V um1' = 1 := by simpa using hum1'val
          obtain ⟨um2, hum2, hresult⟩ := bind_ok_inv hresult
          have hum2val := add256_inv hum2
          rw [hum1val] at hum2val
          have hmod : V val % V den ≠ 0 := by
            intro hmod0
            have h1 : V rem ≠ 0 := by
              intro hr0
              have h2 := hbiff.mpr hr0
              simp at h2
            rw [hremv] at h1
            simp [hmod0] at h1
          have hd2 : 1 < V den := by
            by_contra hle
            have hd1 : V den = 1 := by omega
            rw [hd1, Nat.mod_one] at hmod
            exact hmod rfl
          have hnpos : 0 < V val := by
            by_contra hle
            simp at hle
            rw [hle] at hmod
            simp at hmod
          have hqlt : V q < V val := by
            rw [hqv]
            exact Nat.div_lt_self hnpos hd2
          have hqbound : V q + 1 < 2^256 := by
            have h1 := v_bound val
            omega
          have hum2v : V um2 = V val / V den + 1 := by
            rw [hum2val, Nat.mod_eq_of_lt hqbound, hqv]
          refine ⟨V um2, ?_, ?_, ?_⟩
          · intro result1 hres
            rw [hres] at hresult
            exact (try_into_u128_inv hresult).1.symm
          · intro err hres
            rw [hres] at hresult
            exact try_into_u128_err_inv hresult
          · apply ceil_char hdenpos
            rw [hum2v, if_neg hmod]
    refine ⟨R0, ?_, ?_, ?_⟩
    · intro v hadu
      cases result with
      | Ok result1 =>
        have hR0 : R0 = result1.val := hR0ok result1 rfl
        dsimp only [] at h
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        simp only [lift] at hi
        have hieq : i = UScalar.cast .U128 core.num.U64.MAX :=
          (Result.ok_injective hi).symm
        subst hieq
        by_cases hgt : result1 > UScalar.cast .U128 core.num.U64.MAX
        · rw [if_pos hgt] at h
          have hadu2 : adu = math.token_math.AmountDeltaU64.ExceedsMax
              errors.ErrorCode.TokenMaxExceeded := by
            simpa using Result.ok_injective h.symm
          rw [hadu] at hadu2
          simp at hadu2
        · rw [if_neg hgt] at h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          simp only [lift] at hi1
          have hi1eq : i1 = UScalar.cast .U64 result1 :=
            (Result.ok_injective hi1).symm
          subst hi1eq
          have hadu2 : adu = math.token_math.AmountDeltaU64.Valid
              (UScalar.cast .U64 result1) := by
            simpa using Result.ok_injective h.symm
          rw [hadu] at hadu2
          have hv : v = UScalar.cast .U64 result1 :=
            math.token_math.AmountDeltaU64.Valid.inj hadu2
          have hmaxv : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
            rw [cast_u64_u128]; decide
          have hle : result1.val ≤ 2^64 - 1 := by
            by_contra hle
            apply hgt
            show (UScalar.cast .U128 core.num.U64.MAX).val < result1.val
            rw [hmaxv]; omega
          rw [hR0, hv, cast_u128_u64, Nat.mod_eq_of_lt (by omega)]
      | Err err =>
        dsimp only [] at h
        have hadu2 : adu = math.token_math.AmountDeltaU64.ExceedsMax err := by
          simpa using Result.ok_injective h.symm
        rw [hadu] at hadu2
        simp at hadu2
    · intro e hadu
      cases result with
      | Ok result1 =>
        have hR0 : R0 = result1.val := hR0ok result1 rfl
        dsimp only [] at h
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        simp only [lift] at hi
        have hieq : i = UScalar.cast .U128 core.num.U64.MAX :=
          (Result.ok_injective hi).symm
        subst hieq
        by_cases hgt : result1 > UScalar.cast .U128 core.num.U64.MAX
        · have hmaxv : (UScalar.cast .U128 core.num.U64.MAX).val = 2^64 - 1 := by
            rw [cast_u64_u128]; decide
          have hgtv : 2^64 - 1 < result1.val := by
            have h1 : (UScalar.cast .U128 core.num.U64.MAX).val < result1.val := hgt
            rw [hmaxv] at h1
            exact h1
          omega
        · rw [if_neg hgt] at h
          obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
          have hadu2 : adu = math.token_math.AmountDeltaU64.Valid i1 := by
            simpa using Result.ok_injective h.symm
          rw [hadu] at hadu2
          simp at hadu2
      | Err err =>
        have h1 := hR0err err rfl
        have h2 : (2^64 : Nat) ≤ 2^128 := by norm_num
        omega
    · rw [hNv, hdenv] at hR0char
      exact hR0char
  · dsimp only [] at h
    exact absurd h from_residual_ne_ok

theorem delta_a_valid_inv {p0 p1 liq : Std.U128} {ru : Bool} {v : Std.U64}
    (hlo : 0 < min p0.val p1.val)
    (h : math.token_math.try_get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.Valid v))) :
    (ru = true →
      liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 ≤
        v.val * (max p0.val p1.val * min p0.val p1.val) ∧
      (v.val = 0 ∨ (v.val - 1) * (max p0.val p1.val * min p0.val p1.val) <
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64)) ∧
    (ru = false →
      v.val * (max p0.val p1.val * min p0.val p1.val) ≤
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 ∧
      liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64 <
        (v.val + 1) * (max p0.val p1.val * min p0.val p1.val)) := by
  obtain ⟨R, hRvalid, -, hchar⟩ := delta_a_inv hlo h
  have hRv : R = v.val := hRvalid v rfl
  subst hRv
  constructor
  · intro hru; subst hru; simpa using hchar
  · intro hru; subst hru; simpa using hchar

theorem delta_a_exceeds_inv {p0 p1 liq : Std.U128} {ru : Bool}
    {e : errors.ErrorCode}
    (hlo : 0 < min p0.val p1.val)
    (h : math.token_math.try_get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.ExceedsMax e))) :
    (ru = true →
      (2^64 - 1) * (max p0.val p1.val * min p0.val p1.val) <
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64) ∧
    (ru = false →
      2^64 * (max p0.val p1.val * min p0.val p1.val) ≤
        liq.val * (max p0.val p1.val - min p0.val p1.val) * 2^64) := by
  obtain ⟨R, -, hRexc, hchar⟩ := delta_a_inv hlo h
  have hRge : 2^64 ≤ R := hRexc e rfl
  constructor
  · intro hru; subst hru
    simp only [if_true] at hchar
    obtain ⟨-, hlt⟩ := hchar
    rcases hlt with hR0 | hlt
    · omega
    · have hmul : (2^64 - 1) * (max p0.val p1.val * min p0.val p1.val) ≤
          (R - 1) * (max p0.val p1.val * min p0.val p1.val) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · intro hru; subst hru
    simp only [Bool.false_eq_true, if_false] at hchar
    obtain ⟨hle, -⟩ := hchar
    have hmul : 2^64 * (max p0.val p1.val * min p0.val p1.val) ≤
        R * (max p0.val p1.val * min p0.val p1.val) :=
      Nat.mul_le_mul_right _ hRge
    omega

-- Delta B ExceedsMax lower bound.
theorem delta_b_exceeds_inv {p0 p1 liq : Std.U128} {ru : Bool}
    {e : errors.ErrorCode}
    (h : math.token_math.try_get_amount_delta_b p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.ExceedsMax e))) :
    (ru = true →
      (2^64 - 1) * 2^64 <
        liq.val * (max p0.val p1.val - min p0.val p1.val)) ∧
    (ru = false →
      2^64 * 2^64 ≤
        liq.val * (max p0.val p1.val - min p0.val p1.val)) := by
  obtain ⟨a, b, horder, hav, hbv⟩ := order_spec p0 p1
  unfold math.token_math.try_get_amount_delta_b at h
  obtain ⟨⟨lo, hi⟩, hlohi, h⟩ := bind_ok_inv h
  rw [horder] at hlohi
  have hpair : (lo, hi) = (a, b) := (Result.ok_injective hlohi).symm
  obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq lo hi a b).mp hpair
  obtain ⟨n1, hn1, h⟩ := bind_ok_inv h
  obtain ⟨hn1le, hn1val⟩ := sub_ok hn1
  have hdiff : n1.val = max p0.val p1.val - min p0.val p1.val := by
    rw [hn1val, hav, hbv]
  by_cases hliq : liq = 0#u128
  · rw [if_pos hliq] at h
    simp at h
  · rw [if_neg hliq] at h
    by_cases hn1z : n1 = 0#u128
    · rw [if_pos hn1z] at h
      simp at h
    · rw [if_neg hn1z] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      simp only [lift] at ho
      cases o with
      | none =>
        have hge := checked_mul_none (Result.ok_injective ho)
        rw [hdiff] at hge
        constructor <;> intro _
        · have h1 : (2^64 - 1) * 2^64 < 2^128 := by norm_num
          omega
        · have h1 : 2^64 * 2^64 = 2^128 := by norm_num
          omega
      | some p =>
        obtain ⟨hpval, hpbound⟩ := checked_mul_some (Result.ok_injective ho)
        obtain ⟨i, hi, h⟩ := bind_ok_inv h
        obtain ⟨-, hival⟩ := shr_ok_any hi
        have hq64 : (math.bit_math.Q64_RESOLUTION).val = 64 := by
          simp [math.bit_math.Q64_RESOLUTION]
        rw [hq64] at hival
        obtain ⟨result, hresult, h⟩ := bind_ok_inv h
        simp only [lift] at hresult
        have hresult2 : result = UScalar.cast .U64 i :=
          (Result.ok_injective hresult).symm
        subst hresult2
        have hresval : (UScalar.cast .U64 i).val = p.val / 2^64 := by
          rw [cast_u128_u64, hival]
          apply Nat.mod_eq_of_lt
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          have hpbound2 : p.val < 2^128 := by rw [hpval]; exact hpbound
          nlinarith [hpbound2]
        obtain ⟨should, hshould, h⟩ := bind_ok_inv h
        have hN : liq.val * (max p0.val p1.val - min p0.val p1.val) = p.val := by
          rw [hpval, hdiff]
        cases ru with
        | false =>
          simp only [Bool.false_eq_true, if_false] at hshould
          have hshould2 : should = false := Result.ok_injective hshould.symm
          subst hshould2
          simp only [Bool.false_eq_true, if_false] at h
          simp at h
        | true =>
          obtain ⟨i1, hi1, hshould2⟩ := bind_ok_inv hshould
          simp only [lift] at hi1
          have hi1eq : i1 = p &&& math.bit_math.Q64_MASK :=
            (Result.ok_injective hi1).symm
          subst hi1eq
          have hmask : (math.bit_math.Q64_MASK).val = 2^64 - 1 := by
            simp [math.bit_math.Q64_MASK]
          have hi1val : (p &&& math.bit_math.Q64_MASK).val = p.val % 2^64 := by
            simp only [UScalar.val_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
          have hshould3 : should =
              decide ((p &&& math.bit_math.Q64_MASK) > 0#u128) :=
            (Result.ok_injective hshould2).symm
          subst hshould3
          constructor
          · intro _
            by_cases hmod : p.val % 2^64 = 0
            · have hsh : ¬ ((p &&& math.bit_math.Q64_MASK) > 0#u128) := by
                show ¬ (0#u128).val < (p &&& math.bit_math.Q64_MASK).val
                rw [hi1val, hmod]; simp
              simp only [hsh, decide_false, Bool.false_eq_true, if_false] at h
              simp at h
            · have hsh : ((p &&& math.bit_math.Q64_MASK) > 0#u128) := by
                show (0#u128).val < (p &&& math.bit_math.Q64_MASK).val
                rw [hi1val]; show 0 < p.val % 2^64; omega
              simp only [hsh, decide_true, if_true] at h
              by_cases hmax : UScalar.cast .U64 i = core.num.U64.MAX
              · have hmaxv : (UScalar.cast .U64 i).val = 2^64 - 1 := by
                  rw [hmax]; decide
                rw [hN]
                have hdecomp : p.val / 2^64 * 2^64 + p.val % 2^64 = p.val := by
                  rw [mul_comm]; exact Nat.div_add_mod p.val (2^64)
                omega
              · rw [if_neg hmax] at h
                obtain ⟨result1, hresult1, h⟩ := bind_ok_inv h
                simp at h
          · intro hcontra; simp at hcontra

-- AmountDeltaU64 small inversions.
theorem adu_lte_valid {v x : Std.U64} {b : Bool}
    (h : math.token_math.AmountDeltaU64.lte
      (math.token_math.AmountDeltaU64.Valid v) x = ok b) :
    b = decide (v.val ≤ x.val) := by
  unfold math.token_math.AmountDeltaU64.lte at h
  dsimp only [] at h
  have h1 : decide (v ≤ x) = b := Result.ok_injective h
  exact h1.symm

theorem adu_lte_exceeds {e : errors.ErrorCode} {x : Std.U64} {b : Bool}
    (h : math.token_math.AmountDeltaU64.lte
      (math.token_math.AmountDeltaU64.ExceedsMax e) x = ok b) :
    b = false := by
  unfold math.token_math.AmountDeltaU64.lte at h
  dsimp only [] at h
  exact (Result.ok_injective h).symm

theorem adu_exceeds_max_inv {adu : math.token_math.AmountDeltaU64} {b : Bool}
    (h : math.token_math.AmountDeltaU64.exceeds_max adu = ok b) :
    (b = true ↔ ∃ e, adu = math.token_math.AmountDeltaU64.ExceedsMax e) ∧
    (b = false ↔ ∃ v, adu = math.token_math.AmountDeltaU64.Valid v) := by
  unfold math.token_math.AmountDeltaU64.exceeds_max at h
  cases adu with
  | Valid v =>
    dsimp only [] at h
    have hb : b = false := (Result.ok_injective h).symm
    subst hb
    constructor
    · constructor
      · intro hcontra; simp at hcontra
      · rintro ⟨e, he⟩; simp at he
    · constructor
      · intro _; exact ⟨v, rfl⟩
      · intro _; rfl
  | ExceedsMax e =>
    dsimp only [] at h
    have hb : b = true := (Result.ok_injective h).symm
    subst hb
    constructor
    · constructor
      · intro _; exact ⟨e, rfl⟩
      · intro _; rfl
    · constructor
      · intro hcontra; simp at hcontra
      · rintro ⟨v, hv⟩; simp at hv

theorem adu_value_valid {adu : math.token_math.AmountDeltaU64} {v : Std.U64}
    (h : math.token_math.AmountDeltaU64.value adu = ok v) :
    adu = math.token_math.AmountDeltaU64.Valid v := by
  unfold math.token_math.AmountDeltaU64.value at h
  cases adu with
  | Valid v' =>
    dsimp only [] at h
    have hv : v' = v := Result.ok_injective h
    rw [hv]
  | ExceedsMax e =>
    dsimp only [] at h
    simp at h

-- get_amount_delta Ok means try delta is Valid with same value.
theorem get_delta_a_inv {p0 p1 liq : Std.U128} {ru : Bool} {v : Std.U64}
    (h : math.token_math.get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok v)) :
    math.token_math.try_get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.Valid v)) := by
  unfold math.token_math.get_amount_delta_a at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Ok adu =>
    cases adu with
    | Valid v' =>
      dsimp only [] at h
      have hv : v' = v := by
        have h1 := Result.ok_injective h
        exact core.result.Result.Ok.inj h1
      rw [hr, hv]
    | ExceedsMax e =>
      dsimp only [] at h
      simp at h
  | Err e =>
    dsimp only [] at h
    simp at h

theorem get_delta_b_inv {p0 p1 liq : Std.U128} {ru : Bool} {v : Std.U64}
    (h : math.token_math.get_amount_delta_b p0 p1 liq ru =
      ok (core.result.Result.Ok v)) :
    math.token_math.try_get_amount_delta_b p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.Valid v)) := by
  unfold math.token_math.get_amount_delta_b at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  cases r with
  | Ok adu =>
    cases adu with
    | Valid v' =>
      dsimp only [] at h
      have hv : v' = v := by
        have h1 := Result.ok_injective h
        exact core.result.Result.Ok.inj h1
      rw [hr, hv]
    | ExceedsMax e =>
      dsimp only [] at h
      simp at h
  | Err e =>
    dsimp only [] at h
    simp at h

-- Conversely, try Valid gives get Ok same value.
theorem get_delta_a_of_try {p0 p1 liq : Std.U128} {ru : Bool} {v : Std.U64}
    (h : math.token_math.try_get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.Valid v))) :
    math.token_math.get_amount_delta_a p0 p1 liq ru =
      ok (core.result.Result.Ok v) := by
  unfold math.token_math.get_amount_delta_a
  simp [h]

theorem get_delta_b_of_try {p0 p1 liq : Std.U128} {ru : Bool} {v : Std.U64}
    (h : math.token_math.try_get_amount_delta_b p0 p1 liq ru =
      ok (core.result.Result.Ok (math.token_math.AmountDeltaU64.Valid v))) :
    math.token_math.get_amount_delta_b p0 p1 liq ru =
      ok (core.result.Result.Ok v) := by
  unfold math.token_math.get_amount_delta_b
  simp [h]

theorem checked_add_some {x y z : Std.U128}
    (h : U128.checked_add x y = some z) :
    z.val = x.val + y.val := by
  have hspec := U128.checked_add_bv_spec x y
  rw [h] at hspec
  exact hspec.2.1

theorem checked_sub_some {x y z : Std.U128}
    (h : U128.checked_sub x y = some z) :
    z.val + y.val = x.val := by
  have hspec := U128.checked_sub_bv_spec x y
  rw [h] at hspec
  have h1 := hspec.2.1
  have h2 := hspec.1
  omega

-- Next price from B.
theorem next_b_inv {price liq : Std.U128} {amount : Std.U64}
    {input : Bool} {next : Std.U128}
    (h : math.token_math.get_next_sqrt_price_from_b_round_down
      price liq amount input = ok (core.result.Result.Ok next)) :
    liq.val ≠ 0 ∧
    (input = true →
      next.val = price.val + (amount.val * 2^64) / liq.val) ∧
    (input = false →
      next.val + ((amount.val * 2^64) / liq.val +
        (if (amount.val * 2^64) % liq.val = 0 then 0 else 1)) = price.val) := by
  unfold math.token_math.get_next_sqrt_price_from_b_round_down at h
  obtain ⟨i, hi, h⟩ := bind_ok_inv h
  simp only [lift] at hi
  have hieq : i = UScalar.cast .U128 amount := (Result.ok_injective hi).symm
  subst hieq
  obtain ⟨ax64, hax64, h⟩ := bind_ok_inv h
  obtain ⟨-, hax64val⟩ := shl_ok_any hax64
  have hq64 : (math.bit_math.Q64_RESOLUTION).val = 64 := by
    simp [math.bit_math.Q64_RESOLUTION]
  rw [hq64, cast_u64_u128] at hax64val
  have hax64v : ax64.val = amount.val * 2^64 := by
    rw [hax64val]
    apply Nat.mod_eq_of_lt
    have h1 := u64_bound amount
    calc amount.val * 2^64 < 2^64 * 2^64 :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2^128 := by norm_num
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
  rcases branch_inv hcf with ⟨val, hrval, rfl⟩ | ⟨e, hre, rfl⟩
  · rw [hrval] at hr
    obtain ⟨hliq, hval⟩ := div_ru_inv hr
    rw [hax64v] at hval
    cases input with
    | true =>
      simp only [if_true] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      simp only [lift] at ho
      cases o with
      | none => simp [core.option.Option.ok_or] at h
      | some z =>
        have hzval := checked_add_some (Result.ok_injective ho)
        have hnext : z = next := by
          simp [core.option.Option.ok_or] at h
          exact h
        subst hnext
        refine ⟨hliq, fun _ => ?_, fun hcontra => by simp at hcontra⟩
        rw [hzval, hval]
        simp
    | false =>
      simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      simp only [lift] at ho
      cases o with
      | none => simp [core.option.Option.ok_or] at h
      | some z =>
        have hzval := checked_sub_some (Result.ok_injective ho)
        have hnext : z = next := by
          simp [core.option.Option.ok_or] at h
          exact h
        subst hnext
        refine ⟨hliq, fun hcontra => by simp at hcontra, fun _ => ?_⟩
        rw [hval] at hzval
        by_cases hmod : (amount.val * 2^64) % liq.val = 0
        · rw [if_pos hmod]
          have hif : (if (decide ¬false = true) = true ∧
              (amount.val * 2^64) % liq.val ≠ 0 then 1 else 0) = 0 := by
            rw [if_neg]
            intro hcond
            exact hcond.2 hmod
          rw [hif] at hzval
          omega
        · rw [if_neg hmod]
          have hif : (if (decide ¬false = true) = true ∧
              (amount.val * 2^64) % liq.val ≠ 0 then 1 else 0) = 1 := by
            rw [if_pos ⟨by decide, hmod⟩]
          rw [hif] at hzval
          omega
  · dsimp only [] at h
    exact absurd h from_residual_ne_ok

-- Next price from A.
theorem next_a_inv {price liq : Std.U128} {amount : Std.U64}
    {input : Bool} {next : Std.U128}
    (hprice : 0 < price.val)
    (h : math.token_math.get_next_sqrt_price_from_a_round_up
      price liq amount input = ok (core.result.Result.Ok next)) :
    (amount.val = 0 ∧ next.val = price.val) ∨
    (amount.val ≠ 0 ∧
      4295048016 ≤ next.val ∧
      next.val ≤ 79226673515401279992447579055 ∧
      (input = true →
        liq.val * price.val * 2^64 ≤
          next.val * (liq.val * 2^64 + price.val * amount.val) ∧
        (next.val - 1) * (liq.val * 2^64 + price.val * amount.val) <
          liq.val * price.val * 2^64) ∧
      (input = false →
        price.val * amount.val < liq.val * 2^64 ∧
        liq.val * price.val * 2^64 ≤
          next.val * (liq.val * 2^64 - price.val * amount.val) ∧
        (next.val - 1) * (liq.val * 2^64 - price.val * amount.val) <
          liq.val * price.val * 2^64)) := by
  unfold math.token_math.get_next_sqrt_price_from_a_round_up at h
  by_cases hamount : amount = 0#u64
  · rw [if_pos hamount] at h
    have hnext : price = next := by
      have h1 := Result.ok_injective h
      exact core.result.Result.Ok.inj h1
    left
    constructor
    · rw [hamount]; rfl
    · rw [hnext]
  · rw [if_neg hamount] at h
    have hamountv : amount.val ≠ 0 := by
      intro hv
      apply hamount
      apply UScalar.eq_of_val_eq
      simp [hv]
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    simp only [lift] at hi
    have hieq : i = UScalar.cast .U128 amount := (Result.ok_injective hi).symm
    subst hieq
    obtain ⟨product, hproduct, h⟩ := bind_ok_inv h
    have hproductv : V product = price.val * amount.val := by
      rw [mul256_inv hproduct, cast_u64_u128]
    obtain ⟨um, hum, h⟩ := bind_ok_inv h
    have humv : V um = liq.val * price.val := mul256_inv hum
    obtain ⟨o, ho, h⟩ := bind_ok_inv h
    obtain ⟨r, hr, h⟩ := bind_ok_inv h
    obtain ⟨cf, hcf, h⟩ := bind_ok_inv h
    rcases branch_inv hcf with ⟨val, hrval, rfl⟩ | ⟨e, hre, rfl⟩
    · have hov : o = some val := by
        unfold core.option.Option.ok_or at hr
        rw [hrval] at hr
        cases o with
        | none => simp at hr
        | some val' =>
          simp only [] at hr
          have h1 : val' = val := by
            have h2 := Result.ok_injective hr
            exact core.result.Result.Ok.inj h2
          rw [h1]
      rw [hov] at ho
      obtain ⟨-, hvalv⟩ := checked_shift_word_left_inv ho
      have hNv : V val = liq.val * price.val * 2^64 := by
        rw [hvalv, humv]
      obtain ⟨um1, hum1, h⟩ := bind_ok_inv h
      obtain ⟨um1', hum1', hum1'val⟩ := new_eq 0#u128 liq
      rw [hum1'] at hum1
      have hum1eq : um1' = um1 := Result.ok_injective hum1
      subst hum1eq
      have hum1v : V um1' = liq.val := by simpa using hum1'val
      obtain ⟨lsl, hlsl, h⟩ := bind_ok_inv h
      obtain ⟨hlsl0, hlslwords⟩ := shift_word_left_inv hlsl
      have hlslv : V lsl = liq.val * 2^64 := by
        have hw2 : W um1' 2 = 0 := by
          have h1 := new_eq 0#u128 liq
          obtain ⟨x, hx, hxv⟩ := h1
          have hxeq : um1' = x := by
            rw [hum1'] at hx
            exact Result.ok_injective hx
          subst hxeq
          have hv0 : V um1' = liq.val := by simpa using hxv
          have hbound : V um1' < 2^128 := by
            rw [hv0]; exact u128_bound liq
          by_contra hne
          have hpow := pow_le_v_of_word_ne um1' 3 (by omega) (by omega) hne
          norm_num at hpow
          omega
        have hw3 : W um1' 3 = 0 := by
          have h1 := new_eq 0#u128 liq
          obtain ⟨x, hx, hxv⟩ := h1
          have hxeq : um1' = x := by
            rw [hum1'] at hx
            exact Result.ok_injective hx
          subst hxeq
          have hv0 : V um1' = liq.val := by simpa using hxv
          have hbound : V um1' < 2^128 := by
            rw [hv0]; exact u128_bound liq
          by_contra hne
          have hpow := pow_le_v_of_word_ne um1' 4 (by omega) (by omega) hne
          norm_num at hpow
          omega
        rw [v_eq_w, hlsl0, hlslwords 1 (by omega) (by omega),
          hlslwords 2 (by omega) (by omega),
          hlslwords 3 (by omega) (by omega), hw2]
        show 0 + 2^64 * W um1' 0 + 2^128 * W um1' 1 + 2^192 * 0 =
          liq.val * 2^64
        have hwords01 : W um1' 0 + 2^64 * W um1' 1 = liq.val := by
          have h1 : V um1' = W um1' 0 + 2^64 * W um1' 1 +
              2^128 * W um1' 2 + 2^192 * W um1' 3 := v_eq_w um1'
          rw [hw2, hw3] at h1
          omega
        have h2 : (W um1' 0 + 2^64 * W um1' 1) * 2^64 = liq.val * 2^64 := by
          rw [hwords01]
        nlinarith [h2]
      -- denominator and division, split on input
      cases input with
      | true =>
        simp only [if_true] at h
        obtain ⟨den, hden, h⟩ := bind_ok_inv h
        have hdenv : V den = liq.val * 2^64 + price.val * amount.val := by
          have h1 := add256_inv hden
          rw [hlslv, hproductv] at h1
          rw [h1]
          apply Nat.mod_eq_of_lt
          have hliq := u128_bound liq
          have hpriceb := u128_bound price
          have hamountb := u64_bound amount
          have hmul1 : liq.val * 2^64 < 2^192 := by
            calc liq.val * 2^64 < 2^128 * 2^64 :=
                  Nat.mul_lt_mul_of_pos_right hliq (by positivity)
              _ = 2^192 := by norm_num
          have hmul2 : price.val * amount.val < 2^192 := by
            calc price.val * amount.val < 2^128 * amount.val :=
                  Nat.mul_lt_mul_of_pos_right hpriceb (by omega)
              _ ≤ 2^128 * (2^64 - 1) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ < 2^128 * 2^64 :=
                  Nat.mul_lt_mul_of_pos_left (by norm_num) (by positivity)
              _ = 2^192 := by rw [← pow_add]
          have h192 : (2^192 : Nat) + 2^192 < 2^256 := by
            calc (2^192 : Nat) + 2^192 = 2^193 := by
                    rw [pow_succ']
                    exact (two_mul _).symm
              _ < 2^256 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
          exact lt_trans (Nat.add_lt_add hmul1 hmul2) h192
        have hdenpos : 0 < V den := by
          rw [hdenv]
          have h1 : 0 < price.val * amount.val :=
            Nat.mul_pos hprice (by omega)
          omega
        obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
        obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
        rcases branch_inv hcf1 with ⟨val1, hr1val, rfl⟩ | ⟨e1, hre1, rfl⟩
        · rw [hr1val] at hr1
          have hchar := div_ru_u256_inv hdenpos hr1
          simp only [if_true] at hchar
          rw [hNv, hdenv] at hchar
          dsimp only at h
          by_cases hmin : val1 < math.tick_math.MIN_SQRT_PRICE_X64
          · rw [if_pos hmin] at h
            simp at h
          · rw [if_neg hmin] at h
            by_cases hmax : val1 > math.tick_math.MAX_SQRT_PRICE_X64
            · rw [if_pos hmax] at h
              simp at h
            · rw [if_neg hmax] at h
              have hnext : val1 = next := by
                have h1 := Result.ok_injective h
                exact core.result.Result.Ok.inj h1
              subst hnext
              have hminv : 4295048016 ≤ val1.val := by
                by_contra hle
                apply hmin
                show val1.val < math.tick_math.MIN_SQRT_PRICE_X64.val
                simp [math.tick_math.MIN_SQRT_PRICE_X64]
                omega
              have hmaxv : val1.val ≤ 79226673515401279992447579055 := by
                by_contra hle
                apply hmax
                show math.tick_math.MAX_SQRT_PRICE_X64.val < val1.val
                simp [math.tick_math.MAX_SQRT_PRICE_X64]
                omega
              right
              refine ⟨hamountv, hminv, hmaxv, fun _ => ?_,
                fun hcontra => by simp at hcontra⟩
              obtain ⟨hle, hlt⟩ := hchar
              refine ⟨hle, ?_⟩
              rcases hlt with h0 | hlt
              · omega
              · exact hlt
        · dsimp only [] at h
          exact absurd h from_residual_ne_ok
      | false =>
        simp only [Bool.false_eq_true, if_false] at h
        obtain ⟨b, hb, h⟩ := bind_ok_inv h
        obtain hbiff := lte256_inv hb
        cases b with
        | true =>
          rw [if_pos rfl] at h
          simp at h
        | false =>
          rw [if_neg (by simp)] at h
          have hlt : price.val * amount.val < liq.val * 2^64 := by
            have h1 : ¬ V lsl ≤ V product := by
              intro hle
              have h2 := hbiff.mpr hle
              simp at h2
            rw [hlslv, hproductv] at h1
            omega
          obtain ⟨den, hden, h⟩ := bind_ok_inv h
          have hdenv : V den = liq.val * 2^64 - price.val * amount.val := by
            obtain ⟨c, hc1, hsub⟩ := sub256_inv hden
            rw [hlslv, hproductv] at hsub
            have hdenbound := v_bound den
            have hliq := u128_bound liq
            have hmul1 : liq.val * 2^64 < 2^192 := by
              calc liq.val * 2^64 < 2^128 * 2^64 :=
                    Nat.mul_lt_mul_of_pos_right hliq (by positivity)
                _ = 2^192 := by norm_num
            have h192 : (2^192 : Nat) < 2^256 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
            omega
          have hdenpos : 0 < V den := by
            rw [hdenv]; omega
          obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
          obtain ⟨cf1, hcf1, h⟩ := bind_ok_inv h
          rcases branch_inv hcf1 with ⟨val1, hr1val, rfl⟩ | ⟨e1, hre1, rfl⟩
          · rw [hr1val] at hr1
            have hchar := div_ru_u256_inv hdenpos hr1
            simp only [if_true] at hchar
            rw [hNv, hdenv] at hchar
            dsimp only at h
            by_cases hmin : val1 < math.tick_math.MIN_SQRT_PRICE_X64
            · rw [if_pos hmin] at h
              simp at h
            · rw [if_neg hmin] at h
              by_cases hmax : val1 > math.tick_math.MAX_SQRT_PRICE_X64
              · rw [if_pos hmax] at h
                simp at h
              · rw [if_neg hmax] at h
                have hnext : val1 = next := by
                  have h1 := Result.ok_injective h
                  exact core.result.Result.Ok.inj h1
                subst hnext
                have hminv : 4295048016 ≤ val1.val := by
                  by_contra hle
                  apply hmin
                  show val1.val < math.tick_math.MIN_SQRT_PRICE_X64.val
                  simp [math.tick_math.MIN_SQRT_PRICE_X64]
                  omega
                have hmaxv : val1.val ≤ 79226673515401279992447579055 := by
                  by_contra hle
                  apply hmax
                  show math.tick_math.MAX_SQRT_PRICE_X64.val < val1.val
                  simp [math.tick_math.MAX_SQRT_PRICE_X64]
                  omega
                right
                refine ⟨hamountv, hminv, hmaxv,
                  fun hcontra => by simp at hcontra, fun _ => ?_⟩
                obtain ⟨hle, hlt2⟩ := hchar
                refine ⟨hlt, hle, ?_⟩
                rcases hlt2 with h0 | hlt2
                · omega
                · exact hlt2
          · dsimp only [] at h
            exact absurd h from_residual_ne_ok
    · dsimp only [] at h
      exact absurd h from_residual_ne_ok

-- Fee algebra.
theorem fee_ceil_bound {A ain fee f alf : Nat}
    (hf : f < 1000000)
    (half : alf = A * (1000000 - f) / 1000000)
    (hain : ain ≤ alf)
    (hfee : ain * f ≤ fee * (1000000 - f) ∧
      (fee = 0 ∨ (fee - 1) * (1000000 - f) < ain * f)) :
    ain + fee ≤ A ∧ ain * f ≤ fee * (1000000 - f) := by
  refine ⟨?_, hfee.1⟩
  have halfle : alf * 1000000 ≤ A * (1000000 - f) := by
    rw [half]
    exact Nat.div_mul_le_self _ _
  have hainM : ain * 1000000 ≤ A * (1000000 - f) := by
    calc ain * 1000000 ≤ alf * 1000000 :=
          Nat.mul_le_mul_right _ hain
      _ ≤ A * (1000000 - f) := halfle
  rcases hfee.2 with hfee0 | hfeelt
  · rw [hfee0]
    simp only [add_zero]
    by_contra hgt
    have h1 : A * (1000000 - f) < ain * 1000000 := by
      calc A * (1000000 - f) ≤ A * 1000000 :=
            Nat.mul_le_mul_left _ (by omega)
        _ < ain * 1000000 :=
            Nat.mul_lt_mul_of_pos_right (by omega) (by norm_num)
    omega
  · by_contra hgt
    have hlt : (ain + fee) * (1000000 - f) < (A + 1) * (1000000 - f) := by
      have hexp1 : (ain + fee) * (1000000 - f) =
          ain * (1000000 - f) + fee * (1000000 - f) := by ring
      have hexp2 : ain * 1000000 = ain * (1000000 - f) + ain * f := by
        have h1 : (1000000 - f) + f = 1000000 := by omega
        nlinarith [h1]
      have hexp3 : (A + 1) * (1000000 - f) =
          A * (1000000 - f) + (1000000 - f) := by ring
      have hfee1 : fee * (1000000 - f) =
          (fee - 1) * (1000000 - f) + (1000000 - f) := by
        cases fee with
        | zero =>
          simp at hfeelt
          have hpos : 0 < ain * f := Nat.mul_pos hfeelt.1 hfeelt.2
          have hle := hfee.1
          simp at hle
          omega
        | succ k => simp [Nat.succ_mul]
      omega
    have hlt2 : ain + fee < A + 1 :=
      Nat.lt_of_mul_lt_mul_right hlt
    omega
theorem fee_sub_bound {A ain fee f alf : Nat}
    (hf : f < 1000000)
    (half : alf = A * (1000000 - f) / 1000000)
    (hain : ain ≤ alf)
    (hfee : fee = A - ain) (hainA : ain ≤ A) :
    ain + fee ≤ A ∧ ain * f ≤ fee * (1000000 - f) := by
  have halfle : alf * 1000000 ≤ A * (1000000 - f) := by
    rw [half]
    exact Nat.div_mul_le_self _ _
  have hainM : ain * 1000000 ≤ A * (1000000 - f) := by
    calc ain * 1000000 ≤ alf * 1000000 :=
          Nat.mul_le_mul_right _ hain
      _ ≤ A * (1000000 - f) := halfle
  constructor
  · omega
  · have hexp : fee * (1000000 - f) + ain * f =
        A * (1000000 - f) + ain * f - ain * (1000000 - f) := by
      rw [hfee]
      have h1 : (A - ain) * (1000000 - f) =
          A * (1000000 - f) - ain * (1000000 - f) :=
        Nat.sub_mul A ain _
      rw [h1]
      have h2 : ain * (1000000 - f) ≤ A * (1000000 - f) :=
        Nat.mul_le_mul_right _ hainA
      omega
    have h3 : ain * 1000000 = ain * (1000000 - f) + ain * f := by
      have h1 : (1000000 - f) + f = 1000000 := by omega
      nlinarith [h1]
    omega

-- Next between, TT: from A input.
theorem next_between_tt {P T L alf next : Nat}
    (hTP : T ≤ P) (hP : 0 < P) (hT : 0 < T) (half : 0 < alf)
    (hstrict : alf * T * P < L * (P - T) * 2^64)
    (hnext : 0 < next)
    (hchar1 : L * P * 2^64 ≤ next * (L * 2^64 + P * alf))
    (hchar2 : (next - 1) * (L * 2^64 + P * alf) < L * P * 2^64) :
    T ≤ next ∧ next ≤ P := by
  obtain ⟨d, rfl⟩ : ∃ d, P = T + d := ⟨P - T, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hstrict
  constructor
  · by_contra hlt
    have hnextT : next < T := by omega
    have hL : 0 < L := by
      by_contra hL0
      simp at hL0
      rw [hL0] at hstrict
      simp at hstrict
    have h1 : next * (L * 2^64) < T * (L * 2^64) :=
      Nat.mul_lt_mul_of_pos_right hnextT (by positivity)
    have h2 : next * ((T + d) * alf) ≤ T * ((T + d) * alf) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : next * (L * 2^64 + (T + d) * alf) =
        next * (L * 2^64) + next * ((T + d) * alf) := by ring
    have h3 : T * ((T + d) * alf) = alf * T * (T + d) := by ring
    have h4 : T * (L * 2^64) + L * d * 2^64 = L * (T + d) * 2^64 := by ring
    omega
  · by_contra hgt
    have hnextP : T + d < next := by omega
    have h1 : (T + d) * (L * 2^64 + (T + d) * alf) ≤
        (next - 1) * (L * 2^64 + (T + d) * alf) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (T + d) * (L * 2^64 + (T + d) * alf) =
        L * (T + d) * 2^64 + (T + d) * ((T + d) * alf) := by ring
    have hpos : 0 < (T + d) * ((T + d) * alf) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (by omega) half)
    omega

-- Next between, TF: from B input.
theorem next_between_tf {P T L alf next : Nat}
    (hPT : P ≤ T) (hL : 0 < L)
    (hstrict : alf * 2^64 < L * (T - P))
    (hnext : next = P + (alf * 2^64) / L) :
    P ≤ next ∧ next ≤ T := by
  constructor
  · rw [hnext]
    exact Nat.le_add_right P _
  · have hdiv : (alf * 2^64) / L < T - P := by
      rw [Nat.div_lt_iff_lt_mul hL]
      calc alf * 2^64 < L * (T - P) := hstrict
        _ = (T - P) * L := by ring
    have h1 : next ≤ P + (T - P) := by
      rw [hnext]
      exact Nat.add_le_add_left hdiv.le P
    rwa [Nat.add_sub_cancel' hPT] at h1

-- Next between, FT: from B output.
theorem next_between_ft {P T L A next : Nat}
    (hTP : T ≤ P) (hL : 0 < L)
    (hstrict : (A + 1) * 2^64 ≤ L * (P - T))
    (hnext : next + ((A * 2^64) / L +
      (if (A * 2^64) % L = 0 then 0 else 1)) = P) :
    T ≤ next ∧ next ≤ P := by
  obtain ⟨d, rfl⟩ : ∃ d, P = T + d := ⟨P - T, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hstrict
  set c := (A * 2^64) / L + (if (A * 2^64) % L = 0 then 0 else 1) with hc
  have hceil := ceil_char (N := A * 2^64) (D := L) (v := c) hL rfl
  constructor
  · by_contra hlt
    have hcgt : d < c := by omega
    rcases hceil.2 with hc0 | hclt
    · omega
    · have h1 : d * L ≤ (c - 1) * L := Nat.mul_le_mul_right _ (by omega)
      have h2 : L * d = d * L := by ring
      have h3 : A * 2^64 < (A + 1) * 2^64 := by
        have : (A + 1) * 2^64 = A * 2^64 + 2^64 := by ring
        omega
      have hceil1 := hceil.1
      omega
  · have h1 : next ≤ next + c := Nat.le_add_right next c
    omega

-- Next between, FF: from A output.
theorem next_between_ff {P T L A next : Nat}
    (hPT : P ≤ T) (hP : 0 < P) (hA : 0 < A)
    (hstrict : (A + 1) * T * P ≤ L * (T - P) * 2^64)
    (hlt : P * A < L * 2^64)
    (hnext : 0 < next)
    (hchar1 : L * P * 2^64 ≤ next * (L * 2^64 - P * A))
    (hchar2 : (next - 1) * (L * 2^64 - P * A) < L * P * 2^64) :
    P ≤ next ∧ next ≤ T := by
  obtain ⟨d, rfl⟩ : ∃ d, T = P + d := ⟨T - P, by omega⟩
  simp only [Nat.add_sub_cancel_left] at hstrict
  constructor
  · by_contra hlt2
    have hnextP : next < P := by omega
    have h1 : next * (L * 2^64 - P * A) ≤ (P - 1) * (L * 2^64 - P * A) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (P - 1) * (L * 2^64 - P * A) < P * (L * 2^64 - P * A) := by
      apply Nat.mul_lt_mul_of_pos_right (by omega)
      omega
    have hexp : P * (L * 2^64 - P * A) = L * P * 2^64 - P * (P * A) := by
      have h3 : P * (L * 2^64) = L * P * 2^64 := by ring
      rw [Nat.mul_sub, h3]
    have hpos : 0 < P * (P * A) := Nat.mul_pos hP (Nat.mul_pos hP hA)
    have hle : P * (P * A) ≤ L * P * 2^64 := by
      calc P * (P * A) ≤ P * (L * 2^64) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = L * P * 2^64 := by ring
    omega
  · by_contra hgt
    have hnextT : P + d < next := by omega
    have h1 : (P + d) * (L * 2^64 - P * A) ≤
        (next - 1) * (L * 2^64 - P * A) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : (P + d) * (L * 2^64 - P * A) =
        (P + d) * (L * 2^64) - (P + d) * (P * A) := Nat.mul_sub _ _ _
    have h2 : (P + d) * (P * A) ≤ (P + d) * (L * 2^64) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : (A + 1) * (P + d) * P = (P + d) * (P * A) + (P + d) * P := by
      ring
    have h4 : L * d * 2^64 + L * P * 2^64 = (P + d) * (L * 2^64) := by ring
    have hpos : 0 < (P + d) * P := Nat.mul_pos (by omega) hP
    omega

-- amount_in ≤ alf, TT partial.
theorem ain_le_alf_tt {P L alf ain next : Nat}
    (hnextP : next ≤ P)
    (hchar1 : L * P * 2^64 ≤ next * (L * 2^64 + P * alf))
    (hdelta : (ain = 0 ∨ (ain - 1) * (P * next) < L * (P - next) * 2^64)) :
    ain ≤ alf := by
  by_contra hgt
  have hain : alf + 1 ≤ ain := by omega
  rcases hdelta with h0 | hlt
  · omega
  · have h1 : alf * (P * next) ≤ (ain - 1) * (P * next) :=
      Nat.mul_le_mul_right _ (by omega)
    have hexp : next * (L * 2^64 + P * alf) =
        next * (L * 2^64) + alf * (P * next) := by ring
    obtain ⟨d, rfl⟩ : ∃ d, P = next + d := ⟨P - next, by omega⟩
    simp only [Nat.add_sub_cancel_left] at hlt
    have h2 : L * (next + d) * 2^64 = next * (L * 2^64) + L * d * 2^64 := by
      ring
    omega

-- amount_in ≤ alf, TF partial.
theorem ain_le_alf_tf {P L alf ain next : Nat}
    (hL : 0 < L)
    (hnext : next = P + (alf * 2^64) / L)
    (hdelta : (ain = 0 ∨ (ain - 1) * 2^64 < L * (next - P))) :
    ain ≤ alf := by
  by_contra hgt
  have hain : alf + 1 ≤ ain := by omega
  rcases hdelta with h0 | hlt
  · omega
  · have hfloor : (alf * 2^64) / L * L ≤ alf * 2^64 :=
      Nat.div_mul_le_self _ _
    have h1 : alf * 2^64 ≤ (ain - 1) * 2^64 :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : L * (next - P) = (alf * 2^64) / L * L := by
      rw [hnext]
      simp only [Nat.add_sub_cancel_left]
      ring
    omega

-- Leaf solver: all facts from one compute_swap leaf.
theorem leaf_solver
    {amount : Std.U64} {fee_rate : Std.U16} {liq price target next : Std.U128}
    {exact_in a_to_b : Bool} {ain aout_raw aout fee alf : Std.U64}
    {fixed : math.token_math.AmountDeltaU64}
    (hfee_rate : fee_rate.val < 1000000)
    (hprice : 4295048016 ≤ price.val ∧
      price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧
      target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (hfixed : math.swap_math.try_get_amount_fixed_delta price target liq
      exact_in a_to_b = ok (core.result.Result.Ok fixed))
    (hcase :
      (next = target ∧
        (exact_in = true → ∃ v : Std.U64,
          fixed = math.token_math.AmountDeltaU64.Valid v ∧ ain = v ∧
          v.val ≤ alf.val) ∧
        (exact_in = false → ∃ v : Std.U64,
          fixed = math.token_math.AmountDeltaU64.Valid v ∧ aout_raw = v ∧
          v.val ≤ amount.val)) ∨
      (math.token_math.get_next_sqrt_price price liq
          (if exact_in then alf else amount) exact_in a_to_b =
          ok (core.result.Result.Ok next) ∧
        math.token_math.AmountDeltaU64.lte fixed
          (if exact_in then alf else amount) = ok false))
    (hain_src :
      (exact_in = true → math.swap_math.get_amount_fixed_delta price next liq
        exact_in a_to_b = ok (core.result.Result.Ok ain)) ∧
      (exact_in = false → math.swap_math.get_amount_unfixed_delta price next
        liq exact_in a_to_b = ok (core.result.Result.Ok ain)))
    (haout_src :
      (exact_in = true → math.swap_math.get_amount_unfixed_delta price next
        liq exact_in a_to_b = ok (core.result.Result.Ok aout_raw)) ∧
      (exact_in = false → math.swap_math.get_amount_fixed_delta price next
        liq exact_in a_to_b = ok (core.result.Result.Ok aout_raw)))
    (hcap : aout.val ≤ aout_raw.val ∧
      (exact_in = false → aout.val ≤ amount.val))
    (hfee :
      (ain.val * fee_rate.val ≤ fee.val * (1000000 - fee_rate.val) ∧
        (fee.val = 0 ∨
          (fee.val - 1) * (1000000 - fee_rate.val) <
            ain.val * fee_rate.val)) ∨
      (exact_in = true ∧ next ≠ target ∧ fee.val = amount.val - ain.val ∧
        ain.val ≤ amount.val))
    (half : exact_in = true →
      alf.val = amount.val * (1000000 - fee_rate.val) / 1000000) :
    let lo := min price.val next.val
    let hi := max price.val next.val
    (if a_to_b then target.val ≤ next.val ∧ next.val ≤ price.val
      else price.val ≤ next.val ∧ next.val ≤ target.val) ∧
    (if a_to_b then
      liq.val * (hi - lo) * 2 ^ 64 ≤ ain.val * hi * lo ∧
        aout.val * 2 ^ 64 ≤ liq.val * (hi - lo)
    else
      liq.val * (hi - lo) ≤ ain.val * 2 ^ 64 ∧
        aout.val * hi * lo ≤ liq.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then ain.val + fee.val ≤ amount.val
      else aout.val ≤ amount.val) ∧
    ain.val * fee_rate.val ≤ fee.val * (1000000 - fee_rate.val) := by
  have hpricepos : 0 < price.val := by omega
  have htargetpos : 0 < target.val := by omega
  cases exact_in with
  | true =>
    have halfv := half rfl
    cases a_to_b with
    | true =>
      simp only [if_true] at hdir ⊢
      have hfixed_a : math.token_math.try_get_amount_delta_a price target liq
          true = ok (core.result.Result.Ok fixed) := by
        unfold math.swap_math.try_get_amount_fixed_delta at hfixed
        rwa [if_pos rfl] at hfixed
      have hain_a : math.token_math.try_get_amount_delta_a price next liq
          true =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid ain)) := by
        have h1 := hain_src.1 rfl
        unfold math.swap_math.get_amount_fixed_delta at h1
        rw [if_pos rfl] at h1
        exact get_delta_a_inv h1
      have haout_b : math.token_math.try_get_amount_delta_b price next liq
          false =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid aout_raw)) := by
        have h1 := haout_src.1 rfl
        unfold math.swap_math.get_amount_unfixed_delta at h1
        rw [if_pos rfl] at h1
        exact get_delta_b_inv h1
      have hnextpos : 0 < next.val := by
        rcases hcase with ⟨hnext_eq, -, -⟩ | ⟨hnext_src, -⟩
        · rw [hnext_eq]; omega
        · have hnext_a : math.token_math.get_next_sqrt_price_from_a_round_up
              price liq alf true = ok (core.result.Result.Ok next) := by
            unfold math.token_math.get_next_sqrt_price at hnext_src
            rwa [if_pos rfl] at hnext_src
          rcases next_a_inv hpricepos hnext_a with
            ⟨-, hnext_eq⟩ | ⟨-, hminnext, -, -, -⟩
          · omega
          · omega
      have hain_delta := (delta_a_valid_inv (p0 := price) (p1 := next)
        (lt_min hpricepos hnextpos) hain_a).1 rfl
      have haout_delta := (delta_b_valid_inv haout_b).2 rfl
      have hbetween_ain :
          (target.val ≤ next.val ∧ next.val ≤ price.val) ∧
          ain.val ≤ alf.val := by
        rcases hcase with ⟨hnext_eq, hreach, -⟩ | ⟨hnext_src, hlte⟩
        · obtain ⟨v, -, hainv, hvle⟩ := hreach rfl
          subst hnext_eq
          exact ⟨⟨le_refl _, hdir⟩, by rw [hainv]; exact hvle⟩
        · have hstrict : alf.val * target.val * price.val <
              liq.val * (price.val - target.val) * 2^64 := by
            cases fixed with
            | Valid v =>
              have hlte2 := adu_lte_valid hlte
              have hvgt : alf.val < v.val := by
                by_contra hle
                have hle2 : v.val ≤ alf.val := by omega
                simp [hle2] at hlte2
              have hdelta := (delta_a_valid_inv (p0 := price) (p1 := target)
                (by simp; omega) hfixed_a).1 rfl
              have hmax : max price.val target.val = price.val := by omega
              have hmin : min price.val target.val = target.val := by omega
              rw [hmax, hmin] at hdelta
              rcases hdelta.2 with hv0 | hlt
              · omega
              · have hmul : alf.val * (target.val * price.val) ≤
                    (v.val - 1) * (price.val * target.val) := by
                  have h1 : alf.val * (price.val * target.val) ≤
                      (v.val - 1) * (price.val * target.val) :=
                    Nat.mul_le_mul_right _ (by omega)
                  have h2 : alf.val * (target.val * price.val) =
                      alf.val * (price.val * target.val) := by ring
                  omega
                have h3 : alf.val * target.val * price.val =
                    alf.val * (target.val * price.val) := by ring
                omega
            | ExceedsMax e =>
              have hdelta := (delta_a_exceeds_inv (p0 := price) (p1 := target)
                (by simp; omega) hfixed_a).1 rfl
              have hmax : max price.val target.val = price.val := by omega
              have hmin : min price.val target.val = target.val := by omega
              rw [hmax, hmin] at hdelta
              have hmul : alf.val * (target.val * price.val) ≤
                  (2^64 - 1) * (price.val * target.val) := by
                have h1 : alf.val * (price.val * target.val) ≤
                    (2^64 - 1) * (price.val * target.val) :=
                  Nat.mul_le_mul_right _ (by
                    have := u64_bound alf; omega)
                have h2 : alf.val * (target.val * price.val) =
                    alf.val * (price.val * target.val) := by ring
                omega
              have h3 : alf.val * target.val * price.val =
                  alf.val * (target.val * price.val) := by ring
              omega
          have hnext_a : math.token_math.get_next_sqrt_price_from_a_round_up
              price liq alf true = ok (core.result.Result.Ok next) := by
            unfold math.token_math.get_next_sqrt_price at hnext_src
            rwa [if_pos rfl] at hnext_src
          rcases next_a_inv hpricepos hnext_a with
            ⟨half0, hnext_eq⟩ | ⟨halfne, hminnext, -, hchar_true, -⟩
          · have hain0 : ain.val = 0 := by
              have hmax : max price.val next.val = price.val := by omega
              have hmin : min price.val next.val = price.val := by omega
              rw [hmax, hmin] at hain_delta
              rcases hain_delta.2 with h0 | hlt
              · exact h0
              · simp at hlt
            exact ⟨⟨by omega, by omega⟩, by omega⟩
          · have hchar := hchar_true rfl
            have hbetween := next_between_tt hdir hpricepos htargetpos
              (by omega) hstrict (by omega) hchar.1 hchar.2
            have hmax : max price.val next.val = price.val := by omega
            have hmin : min price.val next.val = next.val := by omega
            rw [hmax, hmin] at hain_delta
            have hain_le := ain_le_alf_tt hbetween.2 hchar.1 hain_delta.2
            exact ⟨hbetween, hain_le⟩
      have hfee_bound : ain.val + fee.val ≤ amount.val ∧
          ain.val * fee_rate.val ≤ fee.val * (1000000 - fee_rate.val) := by
        rcases hfee with hceil | ⟨-, -, hfeesub, hainA⟩
        · exact fee_ceil_bound hfee_rate halfv hbetween_ain.2 hceil
        · exact fee_sub_bound hfee_rate halfv hbetween_ain.2 hfeesub hainA
      refine ⟨hbetween_ain.1, ⟨?_, ?_⟩, hfee_bound.1, hfee_bound.2⟩
      · rw [mul_assoc ain.val (max price.val next.val) (min price.val next.val)]
        exact hain_delta.1
      · calc aout.val * 2^64 ≤ aout_raw.val * 2^64 :=
              Nat.mul_le_mul_right _ hcap.1
          _ ≤ liq.val * (max price.val next.val - min price.val next.val) :=
              haout_delta.1
    | false =>
      simp only [Bool.false_eq_true, if_false] at hdir ⊢
      have hfixed_b : math.token_math.try_get_amount_delta_b price target liq
          true = ok (core.result.Result.Ok fixed) := by
        unfold math.swap_math.try_get_amount_fixed_delta at hfixed
        rwa [if_neg (by simp)] at hfixed
      have hain_b : math.token_math.try_get_amount_delta_b price next liq
          true =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid ain)) := by
        have h1 := hain_src.1 rfl
        unfold math.swap_math.get_amount_fixed_delta at h1
        rw [if_neg (by simp)] at h1
        exact get_delta_b_inv h1
      have haout_a : math.token_math.try_get_amount_delta_a price next liq
          false =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid aout_raw)) := by
        have h1 := haout_src.1 rfl
        unfold math.swap_math.get_amount_unfixed_delta at h1
        rw [if_neg (by simp)] at h1
        exact get_delta_a_inv h1
      have hnextpos : 0 < next.val := by
        rcases hcase with ⟨hnext_eq, -, -⟩ | ⟨hnext_src, -⟩
        · rw [hnext_eq]; omega
        · have hnext_b : math.token_math.get_next_sqrt_price_from_b_round_down
              price liq alf true = ok (core.result.Result.Ok next) := by
            unfold math.token_math.get_next_sqrt_price at hnext_src
            rwa [if_neg (by simp)] at hnext_src
          obtain ⟨-, hnext_eq, -⟩ := next_b_inv hnext_b
          have h1 := hnext_eq rfl
          rw [h1]
          exact Nat.lt_of_lt_of_le (by norm_num)
            (le_trans hprice.1 (Nat.le_add_right _ _))
      have hain_delta := (delta_b_valid_inv hain_b).1 rfl
      have haout_delta := (delta_a_valid_inv (p0 := price) (p1 := next)
        (lt_min hpricepos hnextpos) haout_a).2 rfl
      have hbetween_ain :
          (price.val ≤ next.val ∧ next.val ≤ target.val) ∧
          ain.val ≤ alf.val := by
        rcases hcase with ⟨hnext_eq, hreach, -⟩ | ⟨hnext_src, hlte⟩
        · obtain ⟨v, -, hainv, hvle⟩ := hreach rfl
          subst hnext_eq
          exact ⟨⟨hdir, le_refl _⟩, by rw [hainv]; exact hvle⟩
        · have hstrict : alf.val * 2^64 <
              liq.val * (target.val - price.val) := by
            cases fixed with
            | Valid v =>
              have hlte2 := adu_lte_valid hlte
              have hvgt : alf.val < v.val := by
                by_contra hle
                have hle2 : v.val ≤ alf.val := by omega
                simp [hle2] at hlte2
              have hdelta := (delta_b_valid_inv hfixed_b).1 rfl
              have hmax : max price.val target.val = target.val := by omega
              have hmin : min price.val target.val = price.val := by omega
              rw [hmax, hmin] at hdelta
              rcases hdelta.2 with hv0 | hlt
              · rw [hv0] at hvgt
                exact absurd hvgt (Nat.not_lt_zero _)
              · have hmul : alf.val * 2^64 ≤ (v.val - 1) * 2^64 :=
                  Nat.mul_le_mul_right _ (by omega)
                exact lt_of_le_of_lt hmul hlt
            | ExceedsMax e =>
              have hdelta := (delta_b_exceeds_inv hfixed_b).1 rfl
              have hmax : max price.val target.val = target.val := by omega
              have hmin : min price.val target.val = price.val := by omega
              rw [hmax, hmin] at hdelta
              have hmul : alf.val * 2^64 ≤ (2^64 - 1) * 2^64 :=
                Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (u64_bound alf))
              exact lt_of_le_of_lt hmul hdelta
          have hnext_b : math.token_math.get_next_sqrt_price_from_b_round_down
              price liq alf true = ok (core.result.Result.Ok next) := by
            unfold math.token_math.get_next_sqrt_price at hnext_src
            rwa [if_neg (by simp)] at hnext_src
          obtain ⟨hliq, hnext_eq, -⟩ := next_b_inv hnext_b
          have hnext_eq := hnext_eq rfl
          have hbetween := next_between_tf hdir (by omega) hstrict hnext_eq
          have hmax : max price.val next.val = next.val := by omega
          have hmin : min price.val next.val = price.val := by omega
          rw [hmax, hmin] at hain_delta
          have hain_le := ain_le_alf_tf (by omega) hnext_eq hain_delta.2
          exact ⟨hbetween, hain_le⟩
      have hfee_bound : ain.val + fee.val ≤ amount.val ∧
          ain.val * fee_rate.val ≤ fee.val * (1000000 - fee_rate.val) := by
        rcases hfee with hceil | ⟨-, -, hfeesub, hainA⟩
        · exact fee_ceil_bound hfee_rate halfv hbetween_ain.2 hceil
        · exact fee_sub_bound hfee_rate halfv hbetween_ain.2 hfeesub hainA
      refine ⟨hbetween_ain.1, ⟨?_, ?_⟩, hfee_bound.1, hfee_bound.2⟩
      · exact hain_delta.1
      · calc aout.val * max price.val next.val * min price.val next.val
            = aout.val * (max price.val next.val * min price.val next.val) := by
              ring
          _ ≤ aout_raw.val *
              (max price.val next.val * min price.val next.val) :=
              Nat.mul_le_mul_right _ hcap.1
          _ ≤ liq.val * (max price.val next.val - min price.val next.val) *
              2^64 := haout_delta.1
  | false =>
    cases a_to_b with
    | true =>
      simp only [if_true] at hdir
      simp only [Bool.false_eq_true, if_false, if_true] at ⊢
      have hfixed_b : math.token_math.try_get_amount_delta_b price target liq
          false = ok (core.result.Result.Ok fixed) := by
        unfold math.swap_math.try_get_amount_fixed_delta at hfixed
        rwa [if_neg (by simp)] at hfixed
      have hain_a : math.token_math.try_get_amount_delta_a price next liq
          true =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid ain)) := by
        have h1 := hain_src.2 rfl
        unfold math.swap_math.get_amount_unfixed_delta at h1
        rw [if_neg (by simp)] at h1
        exact get_delta_a_inv h1
      have haout_b : math.token_math.try_get_amount_delta_b price next liq
          false =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid aout_raw)) := by
        have h1 := haout_src.2 rfl
        unfold math.swap_math.get_amount_fixed_delta at h1
        rw [if_neg (by simp)] at h1
        exact get_delta_b_inv h1
      have hbetween : target.val ≤ next.val ∧ next.val ≤ price.val := by
        rcases hcase with ⟨hnext_eq, -, -⟩ | ⟨hnext_src, hlte⟩
        · subst hnext_eq
          exact ⟨le_refl _, hdir⟩
        · have hstrict : (amount.val + 1) * 2^64 ≤
              liq.val * (price.val - target.val) := by
            cases fixed with
            | Valid v =>
              have hlte2 := adu_lte_valid hlte
              have hvgt : amount.val < v.val := by
                by_contra hle
                have hle2 : v.val ≤ amount.val := by omega
                simp [hle2] at hlte2
              have hdelta := (delta_b_valid_inv hfixed_b).2 rfl
              have hmax : max price.val target.val = price.val := by omega
              have hmin : min price.val target.val = target.val := by omega
              rw [hmax, hmin] at hdelta
              have hmul : (amount.val + 1) * 2^64 ≤ v.val * 2^64 :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            | ExceedsMax e =>
              have hdelta := (delta_b_exceeds_inv hfixed_b).2 rfl
              have hmax : max price.val target.val = price.val := by omega
              have hmin : min price.val target.val = target.val := by omega
              rw [hmax, hmin] at hdelta
              have hmul : (amount.val + 1) * 2^64 ≤ 2^64 * 2^64 :=
                Nat.mul_le_mul_right _ (u64_bound amount)
              exact le_trans hmul hdelta
          have hnext_b : math.token_math.get_next_sqrt_price_from_b_round_down
              price liq amount false = ok (core.result.Result.Ok next) := by
            unfold math.token_math.get_next_sqrt_price at hnext_src
            rwa [if_neg (by simp)] at hnext_src
          obtain ⟨hliq, -, hnext_eq⟩ := next_b_inv hnext_b
          exact next_between_ft hdir (by omega) hstrict (hnext_eq rfl)
      have hnextpos : 0 < next.val := by omega
      have hain_delta := (delta_a_valid_inv (p0 := price) (p1 := next)
        (lt_min hpricepos hnextpos) hain_a).1 rfl
      have haout_delta := (delta_b_valid_inv haout_b).2 rfl
      have hfee_ineq : ain.val * fee_rate.val ≤
          fee.val * (1000000 - fee_rate.val) := by
        rcases hfee with hceil | ⟨hcontra, -, -, -⟩
        · exact hceil.1
        · simp at hcontra
      refine ⟨hbetween, ⟨?_, ?_⟩, hcap.2 rfl, hfee_ineq⟩
      · rw [mul_assoc ain.val (max price.val next.val) (min price.val next.val)]
        exact hain_delta.1
      · calc aout.val * 2^64 ≤ aout_raw.val * 2^64 :=
              Nat.mul_le_mul_right _ hcap.1
          _ ≤ liq.val * (max price.val next.val - min price.val next.val) :=
              haout_delta.1
    | false =>
      simp only [Bool.false_eq_true, if_false] at hdir ⊢
      have hfixed_a : math.token_math.try_get_amount_delta_a price target liq
          false = ok (core.result.Result.Ok fixed) := by
        unfold math.swap_math.try_get_amount_fixed_delta at hfixed
        rwa [if_pos rfl] at hfixed
      have hain_b : math.token_math.try_get_amount_delta_b price next liq
          true =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid ain)) := by
        have h1 := hain_src.2 rfl
        unfold math.swap_math.get_amount_unfixed_delta at h1
        rw [if_pos rfl] at h1
        exact get_delta_b_inv h1
      have haout_a : math.token_math.try_get_amount_delta_a price next liq
          false =
          ok (core.result.Result.Ok
            (math.token_math.AmountDeltaU64.Valid aout_raw)) := by
        have h1 := haout_src.2 rfl
        unfold math.swap_math.get_amount_fixed_delta at h1
        rw [if_pos rfl] at h1
        exact get_delta_a_inv h1
      have hbetween : price.val ≤ next.val ∧ next.val ≤ target.val := by
        rcases hcase with ⟨hnext_eq, -, -⟩ | ⟨hnext_src, hlte⟩
        · subst hnext_eq
          exact ⟨hdir, le_refl _⟩
        · have hstrict : (amount.val + 1) * target.val * price.val ≤
              liq.val * (target.val - price.val) * 2^64 := by
            cases fixed with
            | Valid v =>
              have hlte2 := adu_lte_valid hlte
              have hvgt : amount.val < v.val := by
                by_contra hle
                have hle2 : v.val ≤ amount.val := by omega
                simp [hle2] at hlte2
              have hdelta := (delta_a_valid_inv (p0 := price) (p1 := target)
                (by simp; omega) hfixed_a).2 rfl
              have hmax : max price.val target.val = target.val := by omega
              have hmin : min price.val target.val = price.val := by omega
              rw [hmax, hmin] at hdelta
              have hmul : (amount.val + 1) * (target.val * price.val) ≤
                  v.val * (target.val * price.val) :=
                Nat.mul_le_mul_right _ (by omega)
              have h3 : (amount.val + 1) * target.val * price.val =
                  (amount.val + 1) * (target.val * price.val) := by ring
              omega
            | ExceedsMax e =>
              have hdelta := (delta_a_exceeds_inv (p0 := price) (p1 := target)
                (by simp; omega) hfixed_a).2 rfl
              have hmax : max price.val target.val = target.val := by omega
              have hmin : min price.val target.val = price.val := by omega
              rw [hmax, hmin] at hdelta
              have hmul : (amount.val + 1) * (target.val * price.val) ≤
                  2^64 * (target.val * price.val) :=
                Nat.mul_le_mul_right _ (u64_bound amount)
              have h3 : (amount.val + 1) * target.val * price.val =
                  (amount.val + 1) * (target.val * price.val) := by ring
              omega
          have hnext_a : math.token_math.get_next_sqrt_price_from_a_round_up
              price liq amount false = ok (core.result.Result.Ok next) := by
            unfold math.token_math.get_next_sqrt_price at hnext_src
            rwa [if_pos rfl] at hnext_src
          rcases next_a_inv hpricepos hnext_a with
            ⟨-, hnext_eq⟩ | ⟨hamountne, hminnext, -, -, hchar_false⟩
          · omega
          · have hchar := hchar_false rfl
            exact next_between_ff hdir hpricepos (by omega) hstrict
              hchar.1 (by omega) hchar.2.1 hchar.2.2
      have hnextpos : 0 < next.val := by omega
      have hain_delta := (delta_b_valid_inv hain_b).1 rfl
      have haout_delta := (delta_a_valid_inv (p0 := price) (p1 := next)
        (lt_min hpricepos hnextpos) haout_a).2 rfl
      have hfee_ineq : ain.val * fee_rate.val ≤
          fee.val * (1000000 - fee_rate.val) := by
        rcases hfee with hceil | ⟨hcontra, -, -, -⟩
        · exact hceil.1
        · simp at hcontra
      refine ⟨hbetween, ⟨?_, ?_⟩, hcap.2 rfl, hfee_ineq⟩
      · exact hain_delta.1
      · calc aout.val * max price.val next.val * min price.val next.val
            = aout.val * (max price.val next.val * min price.val next.val) := by
              ring
          _ ≤ aout_raw.val *
              (max price.val next.val * min price.val next.val) :=
              Nat.mul_le_mul_right _ hcap.1
          _ ≤ liq.val * (max price.val next.val - min price.val next.val) *
              2^64 := haout_delta.1

-- Fee characterisation from checked_mul_div_round_up equation.
theorem fee_char {ain fee : Std.U64} {f : Nat} {x y z w : Std.U128}
    (hx : x.val = ain.val) (hy : y.val = f) (hz : z.val = 1000000 - f)
    (hf : f < 1000000)
    (h : math.bit_math.checked_mul_div_round_up x y z =
      ok (core.result.Result.Ok w))
    (hfee : fee.val = w.val) :
    ain.val * f ≤ fee.val * (1000000 - f) ∧
    (fee.val = 0 ∨ (fee.val - 1) * (1000000 - f) < ain.val * f) := by
  obtain ⟨-, -, hw⟩ := checked_mul_div_round_up_inv h
  rw [hx, hy, hz] at hw
  apply ceil_char (by omega : 0 < 1000000 - f)
  rw [hfee, hw]

-- get_amount_fixed_delta from try fixed Valid.
theorem get_fixed_of_try {price target liq : Std.U128}
    {exact_in a_to_b : Bool} {v : Std.U64}
    (h : math.swap_math.try_get_amount_fixed_delta price target liq
      exact_in a_to_b =
      ok (core.result.Result.Ok
        (math.token_math.AmountDeltaU64.Valid v))) :
    math.swap_math.get_amount_fixed_delta price target liq exact_in a_to_b =
      ok (core.result.Result.Ok v) := by
  unfold math.swap_math.try_get_amount_fixed_delta at h
  unfold math.swap_math.get_amount_fixed_delta
  by_cases hcond : a_to_b = exact_in
  · rw [if_pos hcond] at h ⊢
    exact get_delta_a_of_try h
  · rw [if_neg hcond] at h ⊢
    exact get_delta_b_of_try h

theorem compute_swap_inv
    (amount : Std.U64) (fee_rate : Std.U16)
    (liq price target : Std.U128) (exact_in a_to_b : Bool)
    (s : math.swap_math.SwapStepComputation)
    (hprice : 4295048016 ≤ price.val ∧
      price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧
      target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : math.swap_math.compute_swap amount fee_rate liq price target
      exact_in a_to_b = ok (core.result.Result.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liq.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liq.val * (hi - lo)
    else
      liq.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liq.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤
      s.fee_amount.val * (1000000 - fee_rate.val) := by
  have hfee_rate : fee_rate.val < 1000000 := by
    have h1 : fee_rate.val < 2^16 := by
      have h2 := fee_rate.hBounds
      simpa using h2
    omega
  have hcast_fee : (UScalar.cast .U128 fee_rate).val = fee_rate.val := by
    simp [UScalar.cast_val_eq]
    have h1 : fee_rate.val < 2^16 := by
      have h2 := fee_rate.hBounds
      simpa using h2
    omega
  unfold math.swap_math.compute_swap at h
  try dsimp only at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨cf, hcf, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r) h
  rcases branch_inv hcf with ⟨fixed, hrval, rfl⟩ | ⟨e, hre, rfl⟩
  · rw [hrval] at hr
    cases exact_in with
    | true =>
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      try dsimp only at h
      obtain ⟨i, hi, h⟩ := bind_ok_inv h
      try simp only [lift] at hi
      have hieq : i = UScalar.cast .U128 amount :=
        (Result.ok_injective hi).symm
      subst hieq
      try dsimp only at h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      try simp only [lift] at hi1
      have hi1eq : i1 = UScalar.cast .U128 fee_rate :=
        (Result.ok_injective hi1).symm
      subst hi1eq
      try dsimp only at h
      obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
      obtain ⟨hi2le, hi2val⟩ := sub_ok hi2
      have hi2v : i2.val = 1000000 - fee_rate.val := by
        rw [hi2val, hcast_fee]
        simp [math.token_math.FEE_RATE_MUL_VALUE]
      try dsimp only at h
      obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
      obtain ⟨cf1, hcf1, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r1) h
      rcases branch_inv hcf1 with ⟨val1, hr1val, rfl⟩ | ⟨e1, hre1, rfl⟩
      · rw [hr1val] at hr1
        obtain ⟨-, -, hval1⟩ := checked_mul_div_inv hr1
        rw [cast_u64_u128, hi2v] at hval1
        simp [math.token_math.FEE_RATE_MUL_VALUE] at hval1
        try dsimp only at h
        obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
        obtain ⟨cf2, hcf2, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r2) h
        rcases branch_inv hcf2 with ⟨alf, hr2val, rfl⟩ | ⟨e2, hre2, rfl⟩
        · rw [hr2val] at hr2
          obtain ⟨halfv, -⟩ := try_from_u64_inv hr2
          rw [hval1] at halfv
          try dsimp only at h
          obtain ⟨b, hb, h⟩ := bind_ok_inv h
          cases b with
          | true =>
            try simp only [Bool.false_eq_true, ↓reduceIte] at h
            try dsimp only at h
            obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
            obtain ⟨cf3, hcf3, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r3) h
            rcases branch_inv hcf3 with ⟨val3, hr3val, rfl⟩ | ⟨e3, hre3, rfl⟩
            · rw [hr3val] at hr3
              simp only [↓reduceIte] at h
              try dsimp only at h
              obtain ⟨b1, hb1, h⟩ := bind_ok_inv (m := fixed.exceeds_max) h
              by_cases hb1t : b1 = true
              · subst hb1t
                try simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨e4, hfixed_eq⟩ := (adu_exceeds_max_inv hb1).1.mp rfl
                subst hfixed_eq
                have hcontra := adu_lte_exceeds hb
                cases hcontra
              · have hb1f : b1 = false := (Bool.not_eq_true b1).mp hb1t
                subst hb1f
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨v, hfixed_eq⟩ := (adu_exceeds_max_inv hb1).2.mp rfl
                try dsimp only at h
                obtain ⟨afd, hafd, h⟩ := bind_ok_inv h
                have hafd_eq : fixed =
                    math.token_math.AmountDeltaU64.Valid afd :=
                  adu_value_valid hafd
                have hfixed_valid := hafd_eq
                rw [hfixed_eq] at hafd_eq
                have hvafd : afd = v :=
                  (math.token_math.AmountDeltaU64.Valid.inj hafd_eq).symm
                have hvle : afd.val ≤ alf.val := by
                  rw [hfixed_eq] at hb
                  have h1 := adu_lte_valid hb
                  rw [hvafd]
                  exact of_decide_eq_true h1.symm
                obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                  bind_ok_inv (m := ok (afd, val3)) h
                have hpair2 : (afd, val3) = (amount_in, amount_out) :=
                  Result.ok_injective hpair
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                try dsimp only at h
                obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                have hcap2 : amount_out1 = val3 :=
                  (Result.ok_injective hcap).symm
                have h2 : (do
                    let i3 ← lift (UScalar.cast .U128 afd)
                    let i4 ← lift (UScalar.cast .U128 fee_rate)
                    let i5 ← lift (UScalar.cast .U128 fee_rate)
                    let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                    let r5 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
                    match cf5 with
                    | core.ops.control_flow.ControlFlow.Continue val5 => do
                      let r6 ←
                        U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
                      let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                      match cf6 with
                      | core.ops.control_flow.ControlFlow.Continue val6 =>
                        ok (core.result.Result.Ok ⟨afd, amount_out1, target, val6⟩)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          math.swap_math.SwapStepComputation
                          errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        math.swap_math.SwapStepComputation
                        (core.convert.FromSame errors.ErrorCode) residual) =
                    ok (core.result.Result.Ok s) := h
                have h := h2
                try dsimp only at h
                obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
                try simp only [lift] at hi3
                have hi3eq : i3 = UScalar.cast .U128 afd :=
                  (Result.ok_injective hi3).symm
                subst hi3eq
                try dsimp only at h
                obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
                try simp only [lift] at hi4
                have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
                  (Result.ok_injective hi4).symm
                subst hi4eq
                try dsimp only at h
                obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
                try simp only [lift] at hi5
                have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
                  (Result.ok_injective hi5).symm
                subst hi5eq
                try dsimp only at h
                obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
                obtain ⟨-, hi6val⟩ := sub_ok hi6
                have hi6v : i6.val = 1000000 - fee_rate.val := by
                  rw [hi6val, hcast_fee]
                  simp [math.token_math.FEE_RATE_MUL_VALUE]
                try dsimp only at h
                obtain ⟨r4, hr4, h⟩ := bind_ok_inv h
                obtain ⟨cf4, hcf4, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r4) h
                rcases branch_inv hcf4 with
                  ⟨val4, hr4val, rfl⟩ | ⟨e4, hre4, rfl⟩
                · rw [hr4val] at hr4
                  try dsimp only at h
                  obtain ⟨r5, hr5, h⟩ := bind_ok_inv h
                  obtain ⟨cf5, hcf5, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r5) h
                  rcases branch_inv hcf5 with
                    ⟨val5, hr5val, rfl⟩ | ⟨e5, hre5, rfl⟩
                  · rw [hr5val] at hr5
                    have hs : s = ⟨afd, amount_out1, target, val5⟩ := by
                      have h1 := Result.ok_injective h
                      have h2 := core.result.Result.Ok.inj h1
                      exact h2.symm
                    subst hs
                    exact leaf_solver (aout := amount_out1) hfee_rate hprice htarget hdir hr
                      (Or.inl ⟨rfl, fun _ => ⟨afd, hfixed_valid, rfl, hvle⟩,
                        fun hcontra => by simp at hcontra⟩)
                      ⟨fun _ => get_fixed_of_try (hfixed_valid ▸ hr),
                        fun hcontra => by simp at hcontra⟩
                      ⟨fun _ => hr3, fun hcontra => by simp at hcontra⟩
                      ⟨le_of_eq (congrArg UScalar.val hcap2),
                        fun hcontra => by simp at hcontra⟩
                      (Or.inl (fee_char (cast_u64_u128 afd) hcast_fee hi6v
                        hfee_rate hr4 (try_from_u64_inv hr5).1))
                      (fun _ => halfv)
                  · dsimp only [] at h
                    exact absurd h from_residual_ne_ok
                · dsimp only [] at h
                  exact absurd h from_residual_ne_ok
            · dsimp only [] at h
              exact absurd h from_residual_ne_ok
          | false =>
            try simp only [Bool.false_eq_true, ↓reduceIte] at h
            try dsimp only at h
            obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
            obtain ⟨cf3, hcf3, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r3) h
            rcases branch_inv hcf3 with ⟨nextv, hr3val, rfl⟩ | ⟨e3, hre3, rfl⟩
            · rw [hr3val] at hr3
              try dsimp only at h
              obtain ⟨r4, hr4, h⟩ := bind_ok_inv h
              obtain ⟨cf4, hcf4, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r4) h
              rcases branch_inv hcf4 with ⟨val4, hr4val, rfl⟩ | ⟨e4, hre4, rfl⟩
              · rw [hr4val] at hr4
                dsimp only [] at h
                by_cases hnext_target : nextv = target
                · rw [if_pos hnext_target] at h
                  have hnext_target2 : target = nextv := hnext_target.symm
                  subst hnext_target2
                  try dsimp only at h
                  obtain ⟨b1, hb1, h⟩ := bind_ok_inv (m := fixed.exceeds_max) h
                  by_cases hb1t : b1 = true
                  · subst hb1t
                    try simp only [Bool.false_eq_true, ↓reduceIte] at h
                    try dsimp only at h
                    obtain ⟨r5, hr5, h⟩ := bind_ok_inv h
                    obtain ⟨cf5, hcf5, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r5) h
                    rcases branch_inv hcf5 with
                      ⟨val5, hr5val, rfl⟩ | ⟨e5, hre5, rfl⟩
                    · rw [hr5val] at hr5
                      obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                        bind_ok_inv (m := ok (val5, val4)) h
                      have hpair2 : (val5, val4) = (amount_in, amount_out) :=
                        Result.ok_injective hpair
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                      try dsimp only at h
                      obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                      have hcap2 : amount_out1 = val4 :=
                        (Result.ok_injective hcap).symm
                      have h2 : (do
                          let i3 ← lift (UScalar.cast .U128 val5)
                          let i4 ← lift (UScalar.cast .U128 fee_rate)
                          let i5 ← lift (UScalar.cast .U128 fee_rate)
                          let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                          let r7 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                          let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                          match cf7 with
                          | core.ops.control_flow.ControlFlow.Continue val7 => do
                            let r8 ←
                              U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val7
                            let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                            match cf8 with
                            | core.ops.control_flow.ControlFlow.Continue val8 =>
                              ok (core.result.Result.Ok ⟨val5, amount_out1, target, val8⟩)
                            | core.ops.control_flow.ControlFlow.Break residual =>
                              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                                math.swap_math.SwapStepComputation
                                errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                              math.swap_math.SwapStepComputation
                              (core.convert.FromSame errors.ErrorCode) residual) =
                          ok (core.result.Result.Ok s) := h
                      have h := h2
                      try dsimp only at h
                      obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
                      try simp only [lift] at hi3
                      have hi3eq : i3 = UScalar.cast .U128 val5 :=
                        (Result.ok_injective hi3).symm
                      subst hi3eq
                      try dsimp only at h
                      obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
                      try simp only [lift] at hi4
                      have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
                        (Result.ok_injective hi4).symm
                      subst hi4eq
                      try dsimp only at h
                      obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
                      try simp only [lift] at hi5
                      have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
                        (Result.ok_injective hi5).symm
                      subst hi5eq
                      try dsimp only at h
                      obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
                      obtain ⟨-, hi6val⟩ := sub_ok hi6
                      have hi6v : i6.val = 1000000 - fee_rate.val := by
                        rw [hi6val, hcast_fee]
                        simp [math.token_math.FEE_RATE_MUL_VALUE]
                      try dsimp only at h
                      obtain ⟨r6, hr6, h⟩ := bind_ok_inv h
                      obtain ⟨cf6, hcf6, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r6) h
                      rcases branch_inv hcf6 with
                        ⟨val6, hr6val, rfl⟩ | ⟨e6, hre6, rfl⟩
                      · rw [hr6val] at hr6
                        try dsimp only at h
                        obtain ⟨r7, hr7, h⟩ := bind_ok_inv h
                        obtain ⟨cf7, hcf7, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r7) h
                        rcases branch_inv hcf7 with
                          ⟨val7, hr7val, rfl⟩ | ⟨e7, hre7, rfl⟩
                        · rw [hr7val] at hr7
                          have hs : s = ⟨val5, amount_out1, target, val7⟩ := by
                            have h1 := Result.ok_injective h
                            have h2 := core.result.Result.Ok.inj h1
                            exact h2.symm
                          subst hs
                          exact leaf_solver (aout := amount_out1) hfee_rate hprice htarget hdir hr
                            (Or.inr ⟨hr3, hb⟩)
                            ⟨fun _ => hr5, fun hcontra => by simp at hcontra⟩
                            ⟨fun _ => hr4, fun hcontra => by simp at hcontra⟩
                            ⟨le_of_eq (congrArg UScalar.val hcap2),
                        fun hcontra => by simp at hcontra⟩
                            (Or.inl (fee_char (cast_u64_u128 val5) hcast_fee hi6v
                              hfee_rate hr6 (try_from_u64_inv hr7).1))
                            (fun _ => halfv)
                        · dsimp only [] at h
                          exact absurd h from_residual_ne_ok
                      · dsimp only [] at h
                        exact absurd h from_residual_ne_ok
                    · dsimp only [] at h
                      exact absurd h from_residual_ne_ok
                  · have hb1f : b1 = false := (Bool.not_eq_true b1).mp hb1t
                    subst hb1f
                    try simp only [Bool.false_eq_true, ↓reduceIte] at h
                    try dsimp only at h
                    obtain ⟨afd, hafd, h⟩ := bind_ok_inv h
                    have hafd_eq : fixed =
                        math.token_math.AmountDeltaU64.Valid afd :=
                      adu_value_valid hafd
                    rw [hafd_eq] at hr
                    obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                      bind_ok_inv (m := ok (afd, val4)) h
                    have hpair2 : (afd, val4) = (amount_in, amount_out) :=
                      Result.ok_injective hpair
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                    try dsimp only at h
                    obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                    have hcap2 : amount_out1 = val4 :=
                      (Result.ok_injective hcap).symm
                    have h2 : (do
                        let i3 ← lift (UScalar.cast .U128 afd)
                        let i4 ← lift (UScalar.cast .U128 fee_rate)
                        let i5 ← lift (UScalar.cast .U128 fee_rate)
                        let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                        let r7 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                        let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                        match cf7 with
                        | core.ops.control_flow.ControlFlow.Continue val7 => do
                          let r8 ←
                            U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val7
                          let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                          match cf8 with
                          | core.ops.control_flow.ControlFlow.Continue val8 =>
                            ok (core.result.Result.Ok ⟨afd, amount_out1, target, val8⟩)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                              math.swap_math.SwapStepComputation
                              errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            math.swap_math.SwapStepComputation
                            (core.convert.FromSame errors.ErrorCode) residual) =
                        ok (core.result.Result.Ok s) := h
                    have h := h2
                    try dsimp only at h
                    obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
                    try simp only [lift] at hi3
                    have hi3eq : i3 = UScalar.cast .U128 afd :=
                      (Result.ok_injective hi3).symm
                    subst hi3eq
                    try dsimp only at h
                    obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
                    try simp only [lift] at hi4
                    have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
                      (Result.ok_injective hi4).symm
                    subst hi4eq
                    try dsimp only at h
                    obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
                    try simp only [lift] at hi5
                    have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
                      (Result.ok_injective hi5).symm
                    subst hi5eq
                    try dsimp only at h
                    obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
                    obtain ⟨-, hi6val⟩ := sub_ok hi6
                    have hi6v : i6.val = 1000000 - fee_rate.val := by
                      rw [hi6val, hcast_fee]
                      simp [math.token_math.FEE_RATE_MUL_VALUE]
                    try dsimp only at h
                    obtain ⟨r6, hr6, h⟩ := bind_ok_inv h
                    obtain ⟨cf6, hcf6, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r6) h
                    rcases branch_inv hcf6 with
                      ⟨val6, hr6val, rfl⟩ | ⟨e6, hre6, rfl⟩
                    · rw [hr6val] at hr6
                      try dsimp only at h
                      obtain ⟨r7, hr7, h⟩ := bind_ok_inv h
                      obtain ⟨cf7, hcf7, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r7) h
                      rcases branch_inv hcf7 with
                        ⟨val7, hr7val, rfl⟩ | ⟨e7, hre7, rfl⟩
                      · rw [hr7val] at hr7
                        have hs : s = ⟨afd, amount_out1, target, val7⟩ := by
                          have h1 := Result.ok_injective h
                          have h2 := core.result.Result.Ok.inj h1
                          exact h2.symm
                        subst hs
                        exact leaf_solver (aout := amount_out1) hfee_rate hprice htarget hdir hr
                          (Or.inr ⟨hr3, by simpa [hafd_eq] using hb⟩)
                          ⟨fun _ => get_fixed_of_try hr, fun hcontra => by simp at hcontra⟩
                          ⟨fun _ => hr4, fun hcontra => by simp at hcontra⟩
                          ⟨le_of_eq (congrArg UScalar.val hcap2),
                        fun hcontra => by simp at hcontra⟩
                          (Or.inl (fee_char (cast_u64_u128 afd) hcast_fee hi6v
                            hfee_rate hr6 (try_from_u64_inv hr7).1))
                          (fun _ => halfv)
                      · dsimp only [] at h
                        exact absurd h from_residual_ne_ok
                    · dsimp only [] at h
                      exact absurd h from_residual_ne_ok
                · simp only [hnext_target, ↓reduceIte] at h
                  try dsimp only at h
                  obtain ⟨r5, hr5, h⟩ := bind_ok_inv h
                  obtain ⟨cf5, hcf5, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r5) h
                  rcases branch_inv hcf5 with
                    ⟨val5, hr5val, rfl⟩ | ⟨e5, hre5, rfl⟩
                  · rw [hr5val] at hr5
                    obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                      bind_ok_inv (m := ok (val5, val4)) h
                    have hpair2 : (val5, val4) = (amount_in, amount_out) :=
                      Result.ok_injective hpair
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                    try dsimp only at h
                    obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                    have hcap2 : amount_out1 = val4 :=
                      (Result.ok_injective hcap).symm
                    try simp only [Bool.false_eq_true, ↓reduceIte] at h
                    try simp only [hnext_target, ↓reduceIte] at h
                    try dsimp only at h
                    obtain ⟨fee_amount, hfee_sub, h⟩ := bind_ok_inv h
                    obtain ⟨hfee_le, hfee_val⟩ := sub_ok hfee_sub
                    have hs : s = ⟨val5, amount_out1, nextv, fee_amount⟩ := by
                      have h1 := Result.ok_injective h
                      have h2 := core.result.Result.Ok.inj h1
                      exact h2.symm
                    subst hs
                    exact leaf_solver (aout := amount_out1) hfee_rate hprice htarget hdir hr
                      (Or.inr ⟨hr3, hb⟩)
                      ⟨fun _ => hr5, fun hcontra => by simp at hcontra⟩
                      ⟨fun _ => hr4, fun hcontra => by simp at hcontra⟩
                      ⟨le_of_eq (congrArg UScalar.val hcap2),
                        fun hcontra => by simp at hcontra⟩
                      (Or.inr ⟨rfl, hnext_target, by omega, by omega⟩)
                      (fun _ => halfv)
                  · dsimp only [] at h
                    exact absurd h from_residual_ne_ok
              · dsimp only [] at h
                exact absurd h from_residual_ne_ok
            · dsimp only [] at h
              exact absurd h from_residual_ne_ok
        · dsimp only [] at h
          exact absurd h from_residual_ne_ok
      · dsimp only [] at h
        exact absurd h from_residual_ne_ok
    | false =>
      try simp only [Bool.false_eq_true, ↓reduceIte] at h
      try dsimp only at h
      obtain ⟨b, hb, h⟩ := bind_ok_inv h
      cases b with
      | true =>
        try simp only [Bool.false_eq_true, ↓reduceIte] at h
        try dsimp only at h
        obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
        obtain ⟨cf1, hcf1, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r1) h
        rcases branch_inv hcf1 with ⟨val1, hr1val, rfl⟩ | ⟨e1, hre1, rfl⟩
        · rw [hr1val] at hr1
          simp only [↓reduceIte] at h
          try dsimp only at h
          obtain ⟨b1, hb1, h⟩ := bind_ok_inv (m := fixed.exceeds_max) h
          cases b1 with
          | true =>
            try simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨e2, hfixed_eq⟩ := (adu_exceeds_max_inv hb1).1.mp rfl
            subst hfixed_eq
            have hcontra := adu_lte_exceeds hb
            cases hcontra
          | false =>
            try simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨v, hfixed_eq⟩ := (adu_exceeds_max_inv hb1).2.mp rfl
            try dsimp only at h
            obtain ⟨afd, hafd, h⟩ := bind_ok_inv h
            have hafd_eq : fixed =
                math.token_math.AmountDeltaU64.Valid afd :=
              adu_value_valid hafd
            have hfixed_valid := hafd_eq
            rw [hfixed_eq] at hafd_eq
            have hvafd : v = afd :=
              math.token_math.AmountDeltaU64.Valid.inj hafd_eq
            have hvle : afd.val ≤ amount.val := by
              rw [hfixed_eq] at hb
              have h1 := adu_lte_valid hb
              rw [← hvafd]
              exact of_decide_eq_true h1.symm
            obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
              bind_ok_inv (m := ok (val1, afd)) h
            have hpair2 : (val1, afd) = (amount_in, amount_out) :=
              Result.ok_injective hpair
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
            try dsimp only at h
            obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
            try simp only [Bool.false_eq_true, if_false] at hcap
            have hcap_facts : amount_out1.val ≤ afd.val ∧
                amount_out1.val ≤ amount.val := by
              by_cases hgt : afd > amount
              · simp only [hgt, ↓reduceIte] at hcap
                have h1 : amount_out1 = amount :=
                  (Result.ok_injective hcap).symm
                subst h1
                constructor
                · exact le_of_lt hgt
                · exact le_refl _
              · simp only [hgt, ↓reduceIte] at hcap
                have h1 : amount_out1 = afd :=
                  (Result.ok_injective hcap).symm
                subst h1
                constructor
                · exact le_refl _
                · exact le_of_not_gt hgt
            have h2 : (do
                let i3 ← lift (UScalar.cast .U128 val1)
                let i4 ← lift (UScalar.cast .U128 fee_rate)
                let i5 ← lift (UScalar.cast .U128 fee_rate)
                let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                let r7 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue val7 => do
                  let r8 ←
                    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val7
                  let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                  match cf8 with
                  | core.ops.control_flow.ControlFlow.Continue val8 =>
                    ok (core.result.Result.Ok ⟨val1, amount_out1, target, val8⟩)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      math.swap_math.SwapStepComputation
                      errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    math.swap_math.SwapStepComputation
                    (core.convert.FromSame errors.ErrorCode) residual) =
                ok (core.result.Result.Ok s) := h
            have h := h2
            try dsimp only at h
            obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
            try simp only [lift] at hi3
            have hi3eq : i3 = UScalar.cast .U128 val1 :=
              (Result.ok_injective hi3).symm
            subst hi3eq
            try dsimp only at h
            obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
            try simp only [lift] at hi4
            have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
              (Result.ok_injective hi4).symm
            subst hi4eq
            try dsimp only at h
            obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
            try simp only [lift] at hi5
            have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
              (Result.ok_injective hi5).symm
            subst hi5eq
            try dsimp only at h
            obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
            obtain ⟨-, hi6val⟩ := sub_ok hi6
            have hi6v : i6.val = 1000000 - fee_rate.val := by
              rw [hi6val, hcast_fee]
              simp [math.token_math.FEE_RATE_MUL_VALUE]
            try dsimp only at h
            obtain ⟨r6, hr6, h⟩ := bind_ok_inv h
            obtain ⟨cf6, hcf6, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r6) h
            rcases branch_inv hcf6 with
              ⟨val6, hr6val, rfl⟩ | ⟨e6, hre6, rfl⟩
            · rw [hr6val] at hr6
              try dsimp only at h
              obtain ⟨r7, hr7, h⟩ := bind_ok_inv h
              obtain ⟨cf7, hcf7, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r7) h
              rcases branch_inv hcf7 with
                ⟨val7, hr7val, rfl⟩ | ⟨e7, hre7, rfl⟩
              · rw [hr7val] at hr7
                have hs : s = ⟨val1, amount_out1, target, val7⟩ := by
                  have h1 := Result.ok_injective h
                  have h2 := core.result.Result.Ok.inj h1
                  exact h2.symm
                subst hs
                exact leaf_solver (alf := amount) (aout := amount_out1) hfee_rate hprice htarget hdir hr
                  (Or.inl ⟨rfl, fun hcontra => by simp at hcontra, fun _ => ⟨afd, hfixed_valid, rfl, hvle⟩⟩)
                  ⟨fun hcontra => by simp at hcontra, fun _ => hr1⟩
                  ⟨fun hcontra => by simp at hcontra, fun _ => get_fixed_of_try (hfixed_valid ▸ hr)⟩
                  ⟨hcap_facts.1, fun _ => hcap_facts.2⟩
                  (Or.inl (fee_char (cast_u64_u128 val1) hcast_fee hi6v
                    hfee_rate hr6 (try_from_u64_inv hr7).1))
                  (fun hcontra => by simp at hcontra)
              · dsimp only [] at h
                exact absurd h from_residual_ne_ok
            · dsimp only [] at h
              exact absurd h from_residual_ne_ok
        · dsimp only [] at h
          exact absurd h from_residual_ne_ok
      | false =>
        try simp only [Bool.false_eq_true, ↓reduceIte] at h
        try dsimp only at h
        obtain ⟨r1, hr1, h⟩ := bind_ok_inv h
        obtain ⟨cf1, hcf1, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r1) h
        rcases branch_inv hcf1 with ⟨nextv, hr1val, rfl⟩ | ⟨e1, hre1, rfl⟩
        · rw [hr1val] at hr1
          try dsimp only at h
          obtain ⟨r2, hr2, h⟩ := bind_ok_inv h
          obtain ⟨cf2, hcf2, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r2) h
          rcases branch_inv hcf2 with ⟨val2, hr2val, rfl⟩ | ⟨e2, hre2, rfl⟩
          · rw [hr2val] at hr2
            dsimp only [] at h
            by_cases hnext_target : nextv = target
            · rw [if_pos hnext_target] at h
              have hnext_target2 : target = nextv := hnext_target.symm
              subst hnext_target2
              try dsimp only at h
              obtain ⟨b1, hb1, h⟩ := bind_ok_inv (m := fixed.exceeds_max) h
              by_cases hb1t : b1 = true
              · subst hb1t
                try simp only [Bool.false_eq_true, ↓reduceIte] at h
                try dsimp only at h
                obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
                obtain ⟨cf3, hcf3, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r3) h
                rcases branch_inv hcf3 with
                  ⟨val3, hr3val, rfl⟩ | ⟨e3, hre3, rfl⟩
                · rw [hr3val] at hr3
                  obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                    bind_ok_inv (m := ok (val2, val3)) h
                  have hpair2 : (val2, val3) = (amount_in, amount_out) :=
                    Result.ok_injective hpair
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                  try dsimp only at h
                  obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                  try simp only [Bool.false_eq_true, if_false] at hcap
                  have hcap_facts : amount_out1.val ≤ val3.val ∧
                      amount_out1.val ≤ amount.val := by
                    by_cases hgt : val3 > amount
                    · simp only [hgt, ↓reduceIte] at hcap
                      have h1 : amount_out1 = amount :=
                        (Result.ok_injective hcap).symm
                      subst h1
                      constructor
                      · exact le_of_lt hgt
                      · exact le_refl _
                    · simp only [hgt, ↓reduceIte] at hcap
                      have h1 : amount_out1 = val3 :=
                        (Result.ok_injective hcap).symm
                      subst h1
                      constructor
                      · exact le_refl _
                      · exact le_of_not_gt hgt
                  have h2 : (do
                      let i3 ← lift (UScalar.cast .U128 val2)
                      let i4 ← lift (UScalar.cast .U128 fee_rate)
                      let i5 ← lift (UScalar.cast .U128 fee_rate)
                      let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                      let r7 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue val7 => do
                        let r8 ←
                          U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val7
                        let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                        match cf8 with
                        | core.ops.control_flow.ControlFlow.Continue val8 =>
                          ok (core.result.Result.Ok ⟨val2, amount_out1, target, val8⟩)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            math.swap_math.SwapStepComputation
                            errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          math.swap_math.SwapStepComputation
                          (core.convert.FromSame errors.ErrorCode) residual) =
                      ok (core.result.Result.Ok s) := h
                  have h := h2
                  try dsimp only at h
                  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
                  try simp only [lift] at hi3
                  have hi3eq : i3 = UScalar.cast .U128 val2 :=
                    (Result.ok_injective hi3).symm
                  subst hi3eq
                  try dsimp only at h
                  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
                  try simp only [lift] at hi4
                  have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
                    (Result.ok_injective hi4).symm
                  subst hi4eq
                  try dsimp only at h
                  obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
                  try simp only [lift] at hi5
                  have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
                    (Result.ok_injective hi5).symm
                  subst hi5eq
                  try dsimp only at h
                  obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
                  obtain ⟨-, hi6val⟩ := sub_ok hi6
                  have hi6v : i6.val = 1000000 - fee_rate.val := by
                    rw [hi6val, hcast_fee]
                    simp [math.token_math.FEE_RATE_MUL_VALUE]
                  try dsimp only at h
                  obtain ⟨r6, hr6, h⟩ := bind_ok_inv h
                  obtain ⟨cf6, hcf6, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r6) h
                  rcases branch_inv hcf6 with
                    ⟨val6, hr6val, rfl⟩ | ⟨e6, hre6, rfl⟩
                  · rw [hr6val] at hr6
                    try dsimp only at h
                    obtain ⟨r7, hr7, h⟩ := bind_ok_inv h
                    obtain ⟨cf7, hcf7, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r7) h
                    rcases branch_inv hcf7 with
                      ⟨val7, hr7val, rfl⟩ | ⟨e7, hre7, rfl⟩
                    · rw [hr7val] at hr7
                      have hs : s = ⟨val2, amount_out1, target, val7⟩ := by
                        have h1 := Result.ok_injective h
                        have h2 := core.result.Result.Ok.inj h1
                        exact h2.symm
                      subst hs
                      exact leaf_solver (alf := amount) (aout := amount_out1) hfee_rate hprice htarget hdir hr
                        (Or.inr ⟨hr1, hb⟩)
                        ⟨fun hcontra => by simp at hcontra, fun _ => hr2⟩
                        ⟨fun hcontra => by simp at hcontra, fun _ => hr3⟩
                        ⟨hcap_facts.1, fun _ => hcap_facts.2⟩
                        (Or.inl (fee_char (cast_u64_u128 val2) hcast_fee hi6v
                          hfee_rate hr6 (try_from_u64_inv hr7).1))
                        (fun hcontra => by simp at hcontra)
                    · dsimp only [] at h
                      exact absurd h from_residual_ne_ok
                  · dsimp only [] at h
                    exact absurd h from_residual_ne_ok
                · dsimp only [] at h
                  exact absurd h from_residual_ne_ok
              · have hb1f : b1 = false := (Bool.not_eq_true b1).mp hb1t
                subst hb1f
                try simp only [Bool.false_eq_true, ↓reduceIte] at h
                try dsimp only at h
                obtain ⟨afd, hafd, h⟩ := bind_ok_inv h
                have hafd_eq : fixed =
                    math.token_math.AmountDeltaU64.Valid afd :=
                  adu_value_valid hafd
                rw [hafd_eq] at hr
                obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                  bind_ok_inv (m := ok (val2, afd)) h
                have hpair2 : (val2, afd) = (amount_in, amount_out) :=
                  Result.ok_injective hpair
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                try dsimp only at h
                obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                try simp only [Bool.false_eq_true, if_false] at hcap
                have hcap_facts : amount_out1.val ≤ afd.val ∧
                    amount_out1.val ≤ amount.val := by
                  by_cases hgt : afd > amount
                  · simp only [hgt, ↓reduceIte] at hcap
                    have h1 : amount_out1 = amount :=
                      (Result.ok_injective hcap).symm
                    subst h1
                    constructor
                    · exact le_of_lt hgt
                    · exact le_refl _
                  · simp only [hgt, ↓reduceIte] at hcap
                    have h1 : amount_out1 = afd :=
                      (Result.ok_injective hcap).symm
                    subst h1
                    constructor
                    · exact le_refl _
                    · exact le_of_not_gt hgt
                have h2 : (do
                    let i3 ← lift (UScalar.cast .U128 val2)
                    let i4 ← lift (UScalar.cast .U128 fee_rate)
                    let i5 ← lift (UScalar.cast .U128 fee_rate)
                    let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                    let r7 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val7 => do
                      let r8 ←
                        U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val7
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue val8 =>
                        ok (core.result.Result.Ok ⟨val2, amount_out1, target, val8⟩)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          math.swap_math.SwapStepComputation
                          errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        math.swap_math.SwapStepComputation
                        (core.convert.FromSame errors.ErrorCode) residual) =
                    ok (core.result.Result.Ok s) := h
                have h := h2
                try dsimp only at h
                obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
                try simp only [lift] at hi3
                have hi3eq : i3 = UScalar.cast .U128 val2 :=
                  (Result.ok_injective hi3).symm
                subst hi3eq
                try dsimp only at h
                obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
                try simp only [lift] at hi4
                have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
                  (Result.ok_injective hi4).symm
                subst hi4eq
                try dsimp only at h
                obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
                try simp only [lift] at hi5
                have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
                  (Result.ok_injective hi5).symm
                subst hi5eq
                try dsimp only at h
                obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
                obtain ⟨-, hi6val⟩ := sub_ok hi6
                have hi6v : i6.val = 1000000 - fee_rate.val := by
                  rw [hi6val, hcast_fee]
                  simp [math.token_math.FEE_RATE_MUL_VALUE]
                try dsimp only at h
                obtain ⟨r6, hr6, h⟩ := bind_ok_inv h
                obtain ⟨cf6, hcf6, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r6) h
                rcases branch_inv hcf6 with
                  ⟨val6, hr6val, rfl⟩ | ⟨e6, hre6, rfl⟩
                · rw [hr6val] at hr6
                  try dsimp only at h
                  obtain ⟨r7, hr7, h⟩ := bind_ok_inv h
                  obtain ⟨cf7, hcf7, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r7) h
                  rcases branch_inv hcf7 with
                    ⟨val7, hr7val, rfl⟩ | ⟨e7, hre7, rfl⟩
                  · rw [hr7val] at hr7
                    have hs : s = ⟨val2, amount_out1, target, val7⟩ := by
                      have h1 := Result.ok_injective h
                      have h2 := core.result.Result.Ok.inj h1
                      exact h2.symm
                    subst hs
                    exact leaf_solver (alf := amount) (aout := amount_out1) hfee_rate hprice htarget hdir hr
                      (Or.inr ⟨hr1, by simpa [hafd_eq] using hb⟩)
                      ⟨fun hcontra => by simp at hcontra, fun _ => hr2⟩
                      ⟨fun hcontra => by simp at hcontra, fun _ => get_fixed_of_try hr⟩
                      ⟨hcap_facts.1, fun _ => hcap_facts.2⟩
                      (Or.inl (fee_char (cast_u64_u128 val2) hcast_fee hi6v
                        hfee_rate hr6 (try_from_u64_inv hr7).1))
                      (fun hcontra => by simp at hcontra)
                  · dsimp only [] at h
                    exact absurd h from_residual_ne_ok
                · dsimp only [] at h
                  exact absurd h from_residual_ne_ok
            · simp only [hnext_target, ↓reduceIte] at h
              try dsimp only at h
              obtain ⟨r3, hr3, h⟩ := bind_ok_inv h
              obtain ⟨cf3, hcf3, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r3) h
              rcases branch_inv hcf3 with
                ⟨val3, hr3val, rfl⟩ | ⟨e3, hre3, rfl⟩
              · rw [hr3val] at hr3
                obtain ⟨⟨amount_in, amount_out⟩, hpair, h⟩ :=
                  bind_ok_inv (m := ok (val2, val3)) h
                have hpair2 : (val2, val3) = (amount_in, amount_out) :=
                  Result.ok_injective hpair
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair2
                try dsimp only at h
                obtain ⟨amount_out1, hcap, h⟩ := bind_ok_inv h
                try simp only [Bool.false_eq_true, if_false] at hcap
                have hcap_facts : amount_out1.val ≤ val3.val ∧
                    amount_out1.val ≤ amount.val := by
                  by_cases hgt : val3 > amount
                  · simp only [hgt, ↓reduceIte] at hcap
                    have h1 : amount_out1 = amount :=
                      (Result.ok_injective hcap).symm
                    subst h1
                    constructor
                    · exact le_of_lt hgt
                    · exact le_refl _
                  · simp only [hgt, ↓reduceIte] at hcap
                    have h1 : amount_out1 = val3 :=
                      (Result.ok_injective hcap).symm
                    subst h1
                    constructor
                    · exact le_refl _
                    · exact le_of_not_gt hgt
                have h2 : (do
                    let i3 ← lift (UScalar.cast .U128 val2)
                    let i4 ← lift (UScalar.cast .U128 fee_rate)
                    let i5 ← lift (UScalar.cast .U128 fee_rate)
                    let i6 ← math.token_math.FEE_RATE_MUL_VALUE - i5
                    let r7 ← math.bit_math.checked_mul_div_round_up i3 i4 i6
                    let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                    match cf7 with
                    | core.ops.control_flow.ControlFlow.Continue val7 => do
                      let r8 ←
                        U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val7
                      let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf8 with
                      | core.ops.control_flow.ControlFlow.Continue val8 =>
                        ok (core.result.Result.Ok ⟨val2, amount_out1, nextv, val8⟩)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          math.swap_math.SwapStepComputation
                          errors.ErrorCode.Insts.CoreConvertFromTryFromIntError residual
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        math.swap_math.SwapStepComputation
                        (core.convert.FromSame errors.ErrorCode) residual) =
                    ok (core.result.Result.Ok s) := h
                have h := h2
                try dsimp only at h
                obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
                try simp only [lift] at hi3
                have hi3eq : i3 = UScalar.cast .U128 val2 :=
                  (Result.ok_injective hi3).symm
                subst hi3eq
                try dsimp only at h
                obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
                try simp only [lift] at hi4
                have hi4eq : i4 = UScalar.cast .U128 fee_rate :=
                  (Result.ok_injective hi4).symm
                subst hi4eq
                try dsimp only at h
                obtain ⟨i5, hi5, h⟩ := bind_ok_inv h
                try simp only [lift] at hi5
                have hi5eq : i5 = UScalar.cast .U128 fee_rate :=
                  (Result.ok_injective hi5).symm
                subst hi5eq
                try dsimp only at h
                obtain ⟨i6, hi6, h⟩ := bind_ok_inv h
                obtain ⟨-, hi6val⟩ := sub_ok hi6
                have hi6v : i6.val = 1000000 - fee_rate.val := by
                  rw [hi6val, hcast_fee]
                  simp [math.token_math.FEE_RATE_MUL_VALUE]
                try dsimp only at h
                obtain ⟨r6, hr6, h⟩ := bind_ok_inv h
                obtain ⟨cf6, hcf6, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r6) h
                rcases branch_inv hcf6 with
                  ⟨val6, hr6val, rfl⟩ | ⟨e6, hre6, rfl⟩
                · rw [hr6val] at hr6
                  try dsimp only at h
                  obtain ⟨r7, hr7, h⟩ := bind_ok_inv h
                  obtain ⟨cf7, hcf7, h⟩ :=
                      bind_ok_inv (m := core.result.Result.Insts.CoreOpsTry.branch r7) h
                  rcases branch_inv hcf7 with
                    ⟨val7, hr7val, rfl⟩ | ⟨e7, hre7, rfl⟩
                  · rw [hr7val] at hr7
                    have hs : s = ⟨val2, amount_out1, nextv, val7⟩ := by
                      have h1 := Result.ok_injective h
                      have h2 := core.result.Result.Ok.inj h1
                      exact h2.symm
                    subst hs
                    exact leaf_solver (alf := amount) (aout := amount_out1) hfee_rate hprice htarget hdir hr
                      (Or.inr ⟨hr1, hb⟩)
                      ⟨fun hcontra => by simp at hcontra, fun _ => hr2⟩
                      ⟨fun hcontra => by simp at hcontra, fun _ => hr3⟩
                      ⟨hcap_facts.1, fun _ => hcap_facts.2⟩
                      (Or.inl (fee_char (cast_u64_u128 val2) hcast_fee hi6v
                        hfee_rate hr6 (try_from_u64_inv hr7).1))
                      (fun hcontra => by simp at hcontra)
                  · dsimp only [] at h
                    exact absurd h from_residual_ne_ok
                · dsimp only [] at h
                  exact absurd h from_residual_ne_ok
              · dsimp only [] at h
                exact absurd h from_residual_ne_ok
          · dsimp only [] at h
            exact absurd h from_residual_ne_ok
        · dsimp only [] at h
          exact absurd h from_residual_ne_ok
  · simp only [] at h
    exact absurd h from_residual_ne_ok

end B033
end

theorem orca_whirlpool_math.math.swap_math.compute_swap_rounds_for_pool
    (amount : Aeneas.Std.U64) (fee_rate : Aeneas.Std.U16)
    (liquidity price target : Aeneas.Std.U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation)
    (hprice : 4295048016 ≤ price.val ∧ price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧ target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate liquidity price target
      exact_in a_to_b = Aeneas.Std.Result.ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) :=
  B033.compute_swap_inv amount fee_rate liquidity price target exact_in a_to_b s
    hprice htarget hdir h
