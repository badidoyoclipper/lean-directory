import OrcaWhirlpoolMath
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
      ⟨{ start := s, «end» := e }⟩
      = ok (some e', ⟨{ start := s, «end» := e' }⟩) := by
  refine ⟨UScalar.ofNatCore (e.val - 1) (by scalar_tac), by simp, ?_⟩
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.backward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h, show 1 ≤ e.val by omega]
theorem rev_next_none (s e : Std.Usize) (h : ¬ s.val < e.val) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
      ⟨{ start := s, «end» := e }⟩
      = ok (none, ⟨{ start := s, «end» := e }⟩) := by
  simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.iter.range.UScalarStep.backward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h]
theorem fwd_next (s e : Std.Usize) (h : s.val < e.val) :
    ∃ s' : Std.Usize, s'.val = s.val + 1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e }
      = ok (some s, { start := s', «end» := e }) := by
  have he := e.hBounds
  refine ⟨UScalar.ofNatCore (s.val + 1) (by scalar_tac), by simp, ?_⟩
  simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
    core.cmp.impls.PartialOrdUsize.lt, h,
    show s.val < UScalar.max UScalarTy.Usize by scalar_tac]
theorem fwd_next_none (s e : Std.Usize) (h : ¬ s.val < e.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize
      { start := s, «end» := e }
      = ok (none, { start := s, «end» := e }) := by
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
      (∃ e : Std.Usize, it = ⟨{ start := 0#usize, «end» := e }⟩ ∧ e.val ≤ 4 ∧
        ∀ i, e.val ≤ i → i < 4 → w x i = 0) →
      ∃ k, U256Muldiv.num_words_loop it x.items = ok k ∧
        k.val ≤ 4 ∧ (∀ i, k.val ≤ i → i < 4 → w x i = 0) ∧
        (k.val = 0 ∨ w x (k.val - 1) ≠ 0) := by
    intro it hinv
    unfold U256Muldiv.num_words_loop
    apply loop_exists _ (fun it : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) => ∃ e : Std.Usize, it = ⟨{ start := 0#usize, «end» := e }⟩ ∧ e.val ≤ 4 ∧
        ∀ i, e.val ≤ i → i < 4 → w x i = 0)
      (fun k : Std.Usize => k.val ≤ 4 ∧ (∀ i, k.val ≤ i → i < 4 → w x i = 0) ∧
        (k.val = 0 ∨ w x (k.val - 1) ≠ 0)) (fun it => it.iter.end.val) _ it hinv
    rintro it ⟨e, rfl, he4, hzero⟩
    unfold U256Muldiv.num_words_loop.body
    by_cases he : e.val = 0
    · obtain ⟨e', he'val, hnext⟩ : ∃ e' : Std.Usize, e'.val = e.val ∧
          core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
            (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)
            ⟨{ start := 0#usize, «end» := e }⟩ = ok (none, ⟨{ start := 0#usize, «end» := e }⟩) :=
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
      · refine ⟨.cont ⟨{ start := 0#usize, «end» := e' }⟩, by simp [hnext, hz, hz0], ⟨e', rfl, by omega, ?_⟩, by simp; omega⟩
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
  obtain ⟨k, hk, hkpost⟩ := hloop ⟨{ start := 0#usize, «end» := 4#usize }⟩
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
        (∃ e : Std.Usize, st.1 = ⟨{ start := 1#usize, «end» := e }⟩ ∧ 1 ≤ e.val ∧ e.val ≤ 4 ∧
          (∀ j, e.val ≤ j → j < 4 → w st.2 j = (w x j * 2^s.val) % 2^64 + w x (j-1) / 2^(64-s.val)) ∧
          (∀ j, j < e.val → w st.2 j = w x j)) →
        ∃ y, U256Muldiv.shift_left_loop1 st.1 s st.2 = ok y ∧
          (∀ j, 1 ≤ j → j < 4 → w y j = (w x j * 2^s.val) % 2^64 + w x (j-1) / 2^(64-s.val)) ∧
          w y 0 = w x 0 := by
      intro st hinv
      unfold U256Muldiv.shift_left_loop1
      apply loop_exists _
        (fun st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U =>
          ∃ e : Std.Usize, st.1 = ⟨{ start := 1#usize, «end» := e }⟩ ∧ 1 ≤ e.val ∧ e.val ≤ 4 ∧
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
        refine ⟨.cont (⟨{ start := 1#usize, «end» := i }⟩, y), by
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
    obtain ⟨y1, hy1, hy1w, hy10⟩ := hloop (⟨{ start := 1#usize, «end» := 4#usize }⟩, x)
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
            { start := 1#usize, «end» := NUM_WORDS }
          = ok ⟨{ start := 1#usize, «end» := 4#usize }⟩ := by
        simp [NUM_WORDS, core.iter.traits.iterator.Iterator.rev.trait_default,
          core.iter.traits.iterator.Iterator.rev.default]
      have hy1' : U256Muldiv.shift_left_loop1 ⟨{ start := 1#usize, «end» := 4#usize }⟩ s x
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
        (∃ e : Std.Usize, st.1 = { start := e, «end» := 3#usize } ∧ e.val ≤ 3 ∧
          (∀ j, j < e.val → w st.2 j = w x j / 2^s.val + (w x (j+1) * 2^(64-s.val)) % 2^64) ∧
          (∀ j, e.val ≤ j → w st.2 j = w x j)) →
        ∃ y, U256Muldiv.shift_right_loop1 st.1 s st.2 = ok y ∧
          (∀ j, j < 3 → w y j = w x j / 2^s.val + (w x (j+1) * 2^(64-s.val)) % 2^64) ∧
          w y 3 = w x 3 := by
      intro st hinv
      unfold U256Muldiv.shift_right_loop1
      apply loop_exists _
        (fun st : (core.ops.range.Range Std.Usize) × U =>
          ∃ e : Std.Usize, st.1 = { start := e, «end» := 3#usize } ∧ e.val ≤ 3 ∧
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
        refine ⟨.cont ({ start := e', «end» := 3#usize }, y), by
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
    obtain ⟨y1, hy1, hy1w, hy13⟩ := hloop ({ start := 0#usize, «end» := 3#usize }, x)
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
      have hy1' : U256Muldiv.shift_right_loop1 { start := 0#usize, «end» := 3#usize } s x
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
    ∃ q k, U256Muldiv.div_loop0 ⟨{ start := 0#usize, «end» := e }⟩ d n q0 0#u128
        = ok (q, k) ∧
      v n = v q * w d 0 + k.val ∧ k.val < w d 0 := by
  have hDlt : w d 0 < 2^64 := w_bound d 0
  have hloop : ∀ (st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U × Std.U128),
      (∃ e : Std.Usize, st.1 = ⟨{ start := 0#usize, «end» := e }⟩ ∧ e.val ≤ 4 ∧
        st.2.2.val < w d 0 ∧
        v n = v st.2.1 * w d 0 + st.2.2.val * 2^(64*e.val) + low n e.val ∧
        ∀ j, j < e.val → w st.2.1 j = 0) →
      ∃ q k, U256Muldiv.div_loop0 st.1 d n st.2.1 st.2.2 = ok (q, k) ∧
        v n = v q * w d 0 + k.val ∧ k.val < w d 0 := by
    intro st hinv
    unfold U256Muldiv.div_loop0
    obtain ⟨⟨q, k⟩, hqk, hpost⟩ := loop_exists (fun st => U256Muldiv.div_loop0.body d n st.1 st.2.1 st.2.2)
      (fun st : (core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) × U × Std.U128 =>
        ∃ e : Std.Usize, st.1 = ⟨{ start := 0#usize, «end» := e }⟩ ∧ e.val ≤ 4 ∧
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
        refine ⟨.cont (⟨{ start := 0#usize, «end» := j }⟩, quot', k1), by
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
  exact hloop (⟨{ start := 0#usize, «end» := e }⟩, q0, 0#u128)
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
    ∃ dividend' k, div_loop_loop1 { start := 0#usize, «end» := m } j dividend divisor qhat 0#u128
        = ok (dividend', k) ∧ k.val < 2^64 ∧
      low dividend' (j.val + m.val)
          + qhat.val * low divisor m.val * 2^(64*j.val)
        = low dividend (j.val + m.val) + k.val * 2^(64*(j.val + m.val)) ∧
      ∀ i, (i < j.val ∨ j.val + m.val ≤ i) → i < 4 → w dividend' i = w dividend i := by
  have hloop : ∀ (st : (core.ops.range.Range Std.Usize) × U × Std.U128),
      (∃ i : Std.Usize, st.1 = { start := i, «end» := m } ∧ i.val ≤ m.val ∧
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
        ∃ i : Std.Usize, st.1 = { start := i, «end» := m } ∧ i.val ≤ m.val ∧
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
        refine ⟨.cont ({ start := i', «end» := m }, cur',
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
  exact hloop ({ start := 0#usize, «end» := m }, dividend, 0#u128)
    ⟨0#usize, rfl, by simp, by simp, by simp [low], fun t ht ht4 => rfl⟩

theorem div_loop_loop2_spec (j m : Std.Usize) (dividend divisor : U) (t0 : Std.U128)
    (hjm : j.val + m.val ≤ 4) :
    ∃ dividend' k, div_loop_loop2 { start := 0#usize, «end» := m } j dividend divisor 0#u128 t0
        = ok (dividend', k) ∧ k.val ≤ 1 ∧
      low dividend' (j.val + m.val) + k.val * 2^(64*(j.val + m.val))
        = low dividend (j.val + m.val) + low divisor m.val * 2^(64*j.val) ∧
      ∀ i, (i < j.val ∨ j.val + m.val ≤ i) → i < 4 → w dividend' i = w dividend i := by
  have hloop : ∀ (st : (core.ops.range.Range Std.Usize) × U × Std.U128 × Std.U128),
      (∃ i : Std.Usize, st.1 = { start := i, «end» := m } ∧ i.val ≤ m.val ∧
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
        ∃ i : Std.Usize, st.1 = { start := i, «end» := m } ∧ i.val ≤ m.val ∧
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
        refine ⟨.cont ({ start := i', «end» := m }, cur', k1, t1), by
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
  exact hloop ({ start := 0#usize, «end» := m }, dividend, 0#u128, t0)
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
    (h : U256Muldiv.div_loop1 ⟨{ start := 0#usize, «end» := e0 }⟩ divisor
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
      ∃ e : Std.Usize, st.1 = ⟨{ start := 0#usize, «end» := e }⟩ ∧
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
            (⟨{ start := 0#usize, «end» := e' }⟩, d', q', c') :=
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
  · -- u128 native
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
          { start := 0#usize, «end» := kn }
        = ok ⟨{ start := 0#usize, «end» := kn }⟩ := by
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
        { start := 0#usize, «end» := e0 }
      = ok ⟨{ start := 0#usize, «end» := e0 }⟩ := by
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
        U256Muldiv.div_loop1 ⟨{ start := 0#usize, «end» := e0 }⟩ d'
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

theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) :=
  B030.div_spec n d return_remainder q r h
