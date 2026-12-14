import OrcaWhirlpoolMath
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math
open math
theorem z93 (a:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 a⦃r=>r.val=a.val % 2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
  simp [u256_math.U64_MAX]
  rw [show U64.rMax=2^64-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
theorem z94 (a:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 a⦃r=>r.val=a.val/2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
  have s14:=@z93
  step*
  · unfold u256_math.U64_RESOLUTION;decide
  · unfold u256_math.U64_RESOLUTION at r_post
    simp_all [Nat.shiftRight_eq_div_pow]
def z141 (w:u256_math.U256Muldiv):Nat :=
  (w.items.val.getD 0 0#u64).val+(w.items.val.getD 1 0#u64).val*2^64 +
  (w.items.val.getD 2 0#u64).val*2^128+(w.items.val.getD 3 0#u64).val*2^192
theorem z95 :
    u256_math.U64_MAX⦃r=>r.val=2^64-1⦄:=by
  unfold u256_math.U64_MAX
  simp
  rfl
theorem z132 (a:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo a⦃r=>r.val=a.val % 2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  step*
  simp_all
  rw [show (18446744073709551615:Nat)=2^64-1 by norm_num,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]
theorem z133 (a:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi a⦃r=>r.val=a.val/2^64⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  step*
  · unfold u256_math.U64_RESOLUTION;decide
  · unfold u256_math.U64_RESOLUTION at *
    simp_all [Nat.shiftRight_eq_div_pow]
    have ha:a.val< 2^128:=a.hBounds
    omega
theorem z69 (x y:Nat) (hy:y< 2^64):(x*2^64) ||| y=x*2^64+y:=by
  have h1:((x*2^64) ||| y)/2^64=x:=by
    apply Nat.eq_of_testBit_eq
    intro i
    have hyf:y.testBit (i+64)=false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_div_two_pow (n:=64) _ i,Nat.testBit_or,Nat.testBit_mul_two_pow,hyf]
    simp
  have h2:((x*2^64) ||| y) % 2^64=y:=by
    rw [Nat.or_mod_two_pow,Nat.mul_mod_left,Nat.mod_eq_of_lt hy]
    simp
  have h3:=Nat.div_add_mod ((x*2^64) ||| y) (2^64)
  rw [h1,h2] at h3
  omega
theorem z113 (hi lo:U64) :
    u256_math.hi_lo hi lo⦃r=>r.val=hi.val*2^64+lo.val⦄:=by
  unfold u256_math.hi_lo
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  step*
  · unfold u256_math.U64_RESOLUTION;decide
  · unfold u256_math.U64_RESOLUTION at *
    simp_all [Nat.shiftLeft_eq]
    have hhi:hi.val< 2^64:=hi.hBounds
    have hlo:lo.val< 2^64:=lo.hBounds
    simp only [U128.size,U128.numBits]
    show hi.val*2^64 % 2^128 ||| lo.val=hi.val*2^64+lo.val
    rw [Nat.mod_eq_of_lt (by omega),z69 _ _ hlo]
theorem z122 (h l:U128) :
    u256_math.U256Muldiv.new h l⦃w=>z141 w=h.val*2^128+l.val⦄:=by
  unfold u256_math.U256Muldiv.new
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  step*
  simp [z141]
  have hl:l.val=l.val % 2^64+2^64*(l.val/2^64):=(Nat.mod_add_div l.val (2^64)).symm
  have hh:h.val=h.val % 2^64+2^64*(h.val/2^64):=(Nat.mod_add_div h.val (2^64)).symm
  nlinarith [hl,hh]
set_option maxHeartbeats 1000000 in
theorem z79 (a b:U128) :
    u256_math.mul_u256 a b⦃w=>z141 w=a.val*b.val⦄:=by
  unfold u256_math.mul_u256
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  step*
  · have haB:a.val< 2^128:=a.hBounds
    have hbB:b.val< 2^128:=b.hBounds
    have h1:i.val< 2^64:=by omega
    have h2:i2.val< 2^64:=by omega
    simp only [U128.max_eq]
    nlinarith [Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2)]
  · have haB:a.val< 2^128:=a.hBounds
    have hbB:b.val< 2^128:=b.hBounds
    have h1:i3.val< 2^64:=by omega
    have h2:i1.val< 2^64:=by omega
    simp only [U128.max_eq]
    nlinarith [Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2)]
  · have haB:a.val< 2^128:=a.hBounds
    have hbB:b.val< 2^128:=b.hBounds
    have h1:i3.val< 2^64:=by omega
    have h2:i2.val< 2^64:=by omega
    simp only [U128.max_eq]
    nlinarith [Nat.mul_le_mul (Nat.le_sub_one_of_lt h1) (Nat.le_sub_one_of_lt h2)]
  · have haB:a.val< 2^128:=a.hBounds
    have hbB:b.val< 2^128:=b.hBounds
    have h1:i3.val< 2^64:=by omega
    have h2:i2.val< 2^64:=by omega
    have hc0B:c0.val< 2^128:=c0.hBounds
    have hi4:i4.val< 2^64:=by omega
    have hi5:i5.val< 2^64:=by omega
    have hi7:i7.val< 2^64:=by omega
    have h3:i11.val≤ 2:=by omega
    simp only [U128.max_eq]
    have hm:i3.val*i2.val≤ (2^64-1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
    norm_num at hm
    omega
  · have haB:a.val< 2^128:=a.hBounds
    have hbB:b.val< 2^128:=b.hBounds
    have h1:i3.val< 2^64:=by omega
    have h2:i2.val< 2^64:=by omega
    have hc0B:c0.val< 2^128:=c0.hBounds
    have hi4:i4.val< 2^64:=by omega
    have hi5:i5.val< 2^64:=by omega
    have hi7:i7.val< 2^64:=by omega
    have h3:i11.val≤ 2:=by omega
    have h4:i.val< 2^64:=by omega
    have h5:a1.val≤ (2^64-1)*(2^64-1):=by
      rw [a1_post];exact Nat.mul_le_mul (by omega) (by omega)
    have h6:i13.val≤ 2^64-2:=by omega
    simp only [U128.max_eq]
    have hm:i3.val*i2.val≤ (2^64-1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
    norm_num at hm
    omega
  · have haB:a.val< 2^128:=a.hBounds
    have hbB:b.val< 2^128:=b.hBounds
    have h1:i3.val< 2^64:=by omega
    have h2:i2.val< 2^64:=by omega
    have hc0B:c0.val< 2^128:=c0.hBounds
    have hi4:i4.val< 2^64:=by omega
    have hi5:i5.val< 2^64:=by omega
    have hi7:i7.val< 2^64:=by omega
    have h3:i11.val≤ 2:=by omega
    have h4:i.val< 2^64:=by omega
    have h5:a1.val≤ (2^64-1)*(2^64-1):=by
      rw [a1_post];exact Nat.mul_le_mul (by omega) (by omega)
    have h6:i13.val≤ 2^64-2:=by omega
    have h7:b0.val≤ (2^64-1)*(2^64-1):=by
      rw [b0_post];exact Nat.mul_le_mul (by omega) (by omega)
    have h8:i15.val≤ 2^64-2:=by omega
    simp only [U128.max_eq]
    have hm:i3.val*i2.val≤ (2^64-1)*(2^64-1):=Nat.mul_le_mul (by omega) (by omega)
    norm_num at hm
    omega
  · have ha:a.val=i.val+2^64*i3.val:=by
      have:=(Nat.mod_add_div a.val (2^64)).symm;omega
    have hb:b.val=i1.val+2^64*i2.val:=by
      have:=(Nat.mod_add_div b.val (2^64)).symm;omega
    have hc0:c0.val=i9.val+2^64*i4.val:=by
      have:=(Nat.mod_add_div c0.val (2^64)).symm;omega
    have ha1:a1.val=i5.val+2^64*i13.val:=by
      have:=(Nat.mod_add_div a1.val (2^64)).symm;omega
    have hb0:b0.val=i7.val+2^64*i15.val:=by
      have:=(Nat.mod_add_div b0.val (2^64)).symm;omega
    have hc1:c1.val=i8.val+2^64*i11.val:=by
      have:=(Nat.mod_add_div c1.val (2^64)).symm;omega
    have hab:a.val*b.val=(i.val+2^64*i3.val)*(i1.val+2^64*i2.val):=by
      rw [ha,hb]
    nlinarith [hab,hc0,ha1,hb0,hc1]
def z144 (w:u256_math.U256Muldiv) (i:Nat):Nat :=
  (w.items.val.getD i 0#u64).val
theorem z115 (w:u256_math.U256Muldiv) :
    z141 w=z144 w 0+z144 w 1*2^64+z144 w 2*2^128+z144 w 3*2^192:=rfl
theorem z134 (w:u256_math.U256Muldiv) (i:Nat):z144 w i< 2^64 :=
  (w.items.val.getD i 0#u64).hBounds
theorem z116 (w:u256_math.U256Muldiv):z141 w< 2^256:=by
  rw [z115]
  have h0:=z134 w 0;have h1:=z134 w 1
  have h2:=z134 w 2;have h3:=z134 w 3
  nlinarith
theorem z117 (w:u256_math.U256Muldiv) :
    u256_math.U256Muldiv.copy w⦃w'=>w'=w⦄:=by
  unfold u256_math.U256Muldiv.copy
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  step*
  simp_all [Array.from_slice,Array.to_slice]
theorem z36 (w:u256_math.U256Muldiv) (i:Usize)
    (v:U64) (hi:i.val< 4) :
    u256_math.U256Muldiv.update_word w i v
     ⦃w'=>w'.items.val=w.items.val.set i.val v⦄:=by
  unfold u256_math.U256Muldiv.update_word
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s16:=@z117
  step*
theorem z123 (w:u256_math.U256Muldiv) :
    ∃ a b c d:U64,w.items.val=[a,b,c,d]:=by
  have h:=w.items.property
  match hl:w.items.val with
 | [a,b,c,d] =>exact ⟨a,b,c,d,rfl⟩
 | [] =>simp [hl] at h
 | [_] =>simp [hl] at h
 | [_,_] =>simp [hl] at h
 | [_,_,_] =>simp [hl] at h
 | _ :: _ :: _ :: _ :: _ :: _ =>simp [hl] at h
theorem z37 {w w':u256_math.U256Muldiv} {k:Nat} {v:U64}
    (h:w'.items.val=w.items.val.set k v) (hk:k< 4) (j:Nat) (hj:j< 4) :
    z144 w' j=if j=k then v.val else z144 w j:=by
  obtain ⟨a,b,c,d,hl⟩:=z123 w
  rcases (by omega:k=0∨k=1∨k=2∨k=3) with rfl|rfl|rfl|rfl <;>
    rcases (by omega:j=0∨j=1∨j=2∨j=3) with rfl|rfl|rfl|rfl <;>
    simp [z144,h,hl]
theorem z60 {w:u256_math.U256Muldiv} {a b c d:Nat}
    (h0:z144 w 0=a) (h1:z144 w 1=b) (h2:z144 w 2=c) (h3:z144 w 3=d) :
    z141 w=a+b*2^64+c*2^128+d*2^192:=by
  rw [z115,h0,h1,h2,h3]
theorem z3 (w:u256_math.U256Muldiv)
    (iter:core.ops.range.Range Usize) (result:u256_math.U256Muldiv)
    (hend:iter.end.val=3) (hstart:iter.start.val≤ 3)
    (hinv:∀ j,j< 4→z144 result j =
      if j< iter.start.val then z144 w (j+1) else 0) :
    u256_math.U256Muldiv.shift_word_right_loop iter w result
     ⦃w'=>z141 w'=z141 w/2^64∧∀ j,j< 4 →
        z144 w' j=if j< 3 then z144 w (j+1) else 0⦄:=by
  unfold u256_math.U256Muldiv.shift_word_right_loop
  apply loop.spec_decr_nat
    (measure:=fun p:core.ops.range.Range Usize × u256_math.U256Muldiv =>
      3-p.1.start.val)
    (inv:=fun p:core.ops.range.Range Usize × u256_math.U256Muldiv =>
      p.1.end.val=3∧p.1.start.val≤ 3 ∧
      ∀ j,j< 4→z144 p.2 j=if j< p.1.start.val then z144 w (j+1) else 0)
    (post:=fun w'=>z141 w'=z141 w/2^64∧∀ j,j< 4 →
      z144 w' j=if j< 3 then z144 w (j+1) else 0)
  · rintro ⟨iter,result⟩ ⟨hend,hstart,hinv⟩
    simp only [] at hend hstart hinv
    unfold u256_math.U256Muldiv.shift_word_right_loop.body
    have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s16:=@z117
    have s5:=@z36
    step*
    · have hstart3:iter.start.val=3:=by
        by_cases h:iter.start.val< iter.end.val
        · simp [h] at o_post
          simp_all
        · omega
      have hw0:=hinv 0 (by norm_num)
      have hw1:=hinv 1 (by norm_num)
      have hw2:=hinv 2 (by norm_num)
      have hw3:=hinv 3 (by norm_num)
      simp [hstart3] at hw0 hw1 hw2 hw3
      refine ⟨?_,fun j hj=>by
        have:=hinv j hj
        simp [hstart3] at this
        exact this⟩
      rw [z60 hw0 hw1 hw2 hw3,z115]
      have hb0:=z134 w 0
      omega
    · have hlt:iter.start.val< iter.end.val:=by
        by_contra h
        simp [h] at o_post
        simp_all
      simp [hlt] at o_post
      obtain ⟨rfl,hiter1⟩:=o_post
      rename_i hsome
      obtain rfl:i=iter.start:=Option.some.inj hsome.symm
      have hend1:iter1.end.val=3:=by rw [o_post1];exact hend
      have hi3:iter.start.val< 3:=by omega
      have ha:({ items:=a }:u256_math.U256Muldiv).items.val =
          result.items.val.set iter.start.val i2:=by simp [a_post]
      have hi2:i2.val=z144 w (iter.start.val+1):=by
        simp [z144,i2_post,i1_post,List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show iter.start.val+1< w.items.val.length by
            simp [w.items.property];omega)]
      refine ⟨by omega,by omega,?_,by omega⟩
      intro j hj
      rw [z37 ha (by omega) j hj]
      by_cases hji:j=iter.start.val
      · simp [hji,hiter1,hi2]
      · have:=hinv j hj
        simp [hji,hiter1] at this ⊢
        split_ifs at this ⊢<;>omega
  · exact ⟨hend,hstart,hinv⟩
theorem z70 (x y n:Nat) (hx:x< 2^n) :
    x ||| (y*2^n)=x+y*2^n:=by
  have h1:(x ||| (y*2^n))/2^n=y:=by
    apply Nat.eq_of_testBit_eq
    intro i
    have hxf:x.testBit (i+n)=false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.testBit_div_two_pow (n:=n) _ i,Nat.testBit_or,Nat.testBit_mul_two_pow,hxf]
    simp
  have h2:(x ||| (y*2^n)) % 2^n=x:=by
    rw [Nat.or_mod_two_pow,Nat.mul_mod_left,Nat.mod_eq_of_lt hx]
    simp
  have h3:=Nat.div_add_mod (x ||| (y*2^n)) (2^n)
  rw [h1,h2] at h3
  rw [Nat.mul_comm (2^n) y] at h3
  omega
theorem z10 (w:u256_math.U256Muldiv) :
    u256_math.U256Muldiv.shift_word_right w
     ⦃w'=>z141 w'=z141 w/2^64∧∀ j,j< 4 →
        z144 w' j=if j< 3 then z144 w (j+1) else 0⦄:=by
  unfold u256_math.U256Muldiv.shift_word_right
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s16:=@z117
  have s5:=@z36
  step*
  · unfold u256_math.NUM_WORDS;simp
  · apply z3
    · show i.val=3
      simp [u256_math.NUM_WORDS] at i_post;omega
    · show (0#usize).val≤ 3;simp
    · intro j hj
      simp
      have hval:z141 result=0:=by omega
      rw [z115] at hval
      rcases (by omega:j=0∨j=1∨j=2∨j=3) with rfl|rfl|rfl|rfl<;>omega
theorem z8 (w:u256_math.U256Muldiv)
    (iter:core.ops.range.Range Usize) (shift:U32)
    (result:u256_math.U256Muldiv)
    (hshift:shift.val=32) (hend:iter.end.val=3) (hstart:iter.start.val≤ 3)
    (hinv:∀ j,j< 4→z144 result j =
      if j< iter.start.val then ((z141 w/2^32)/2^(64*j)) % 2^64
      else z144 w j) :
    u256_math.U256Muldiv.shift_right_loop1 iter shift result
     ⦃w'=>∀ j,j< 4→z144 w' j =
        if j< 3 then ((z141 w/2^32)/2^(64*j)) % 2^64 else z144 w j⦄:=by
  unfold u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat
    (measure:=fun p:core.ops.range.Range Usize × u256_math.U256Muldiv =>
      3-p.1.start.val)
    (inv:=fun p:core.ops.range.Range Usize × u256_math.U256Muldiv =>
      p.1.end.val=3∧p.1.start.val≤ 3 ∧
      ∀ j,j< 4→z144 p.2 j =
        if j< p.1.start.val then ((z141 w/2^32)/2^(64*j)) % 2^64
        else z144 w j)
    (post:=fun w'=>∀ j,j< 4→z144 w' j =
      if j< 3 then ((z141 w/2^32)/2^(64*j)) % 2^64 else z144 w j)
  · rintro ⟨iter,result⟩ ⟨hend,hstart,hinv⟩
    simp only [] at hend hstart hinv
    unfold u256_math.U256Muldiv.shift_right_loop1.body
    have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s16:=@z117
    have s5:=@z36
    have s2:=@z10
    step*
    · simp [u256_math.U64_RESOLUTION]
      omega
    · simp [u256_math.U64_RESOLUTION] at i5_post
      omega
    · have hlt:iter.start.val< iter.end.val:=by
        by_contra h
        simp [h] at o_post
        simp_all
      simp [hlt] at o_post
      obtain ⟨rfl,hiter1⟩:=o_post
      rename_i hsome
      obtain rfl:i=iter.start:=Option.some.inj hsome.symm
      have hend1:iter1.end.val=3:=by rw [o_post1];exact hend
      have hi3:iter.start.val< 3:=by omega
      have ha:({ items:=a }:u256_math.U256Muldiv).items.val =
          result.items.val.set iter.start.val i7:=by simp [a_post]
      have hword_i:i1.val=z144 w iter.start.val:=by
        have h1:i1.val=z144 result iter.start.val:=by
          simp [z144,i1_post,List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show iter.start.val< result.items.val.length by
              simp [result.items.property];omega)]
        rw [h1,hinv _ (by omega)]
        simp
      have hword_i4:i4.val=z144 w (iter.start.val+1):=by
        have h1:i4.val=z144 result (iter.start.val+1):=by
          simp [z144,i4_post,i3_post,List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show iter.start.val+1< result.items.val.length by
              simp [result.items.property];omega)]
        rw [h1,hinv _ (by omega)]
        simp
      have hi7:i7.val=((z141 w/2^32)/2^(64*iter.start.val)) % 2^64:=by
        simp at i7_post
        rw [hshift,Nat.shiftRight_eq_div_pow] at i2_post
        simp [u256_math.U64_RESOLUTION,hshift] at i5_post
        rw [i5_post,Nat.shiftLeft_eq] at i6_post
        simp only [U64.size,U64.numBits,UScalarTy.U64_numBits_eq] at i6_post
        rw [i7_post,i2_post,i6_post,hword_i,hword_i4]
        have hmod:(z144 w (iter.start.val+1)*2^32) % 2^64 =
            (z144 w (iter.start.val+1) % 2^32)*2^32:=by omega
        rw [hmod,z70 _ _ 32 (by have:=z134 w iter.start.val;omega)]
        have hb0:=z134 w 0
        have hb1:=z134 w 1
        have hb2:=z134 w 2
        have hb3:=z134 w 3
        rcases (by omega:iter.start.val=0∨iter.start.val=1 ∨
            iter.start.val=2) with h|h|h<;>rw [h] <;>
          simp [z115]<;>omega
      refine ⟨hend1,by omega,?_,by omega⟩
      intro j hj
      rw [z37 ha (by omega) j hj]
      by_cases hji:j=iter.start.val
      · simp [hji,hiter1,hi7]
      · have:=hinv j hj
        simp [hji,hiter1] at this ⊢
        split_ifs at this ⊢<;>omega
  · exact ⟨hend,hstart,hinv⟩
theorem z9 (w:u256_math.U256Muldiv)
    (shift:U32) (result:u256_math.U256Muldiv)
    (hinv:(shift.val=96∧result=w) ∨
      (shift.val=32∧z141 result=z141 w/2^64 ∧
        ∀ j,j< 4→z144 result j=if j< 3 then z144 w (j+1) else 0)) :
    u256_math.U256Muldiv.shift_right_loop0 shift result
     ⦃p=>p.1.val=32∧z141 p.2=z141 w/2^64 ∧
        ∀ j,j< 4→z144 p.2 j=if j< 3 then z144 w (j+1) else 0⦄:=by
  unfold u256_math.U256Muldiv.shift_right_loop0
  apply loop.spec_decr_nat
    (measure:=fun p:U32 × u256_math.U256Muldiv=>p.1.val)
    (inv:=fun p:U32 × u256_math.U256Muldiv =>
      (p.1.val=96∧p.2=w) ∨
      (p.1.val=32∧z141 p.2=z141 w/2^64 ∧
        ∀ j,j< 4→z144 p.2 j=if j< 3 then z144 w (j+1) else 0))
    (post:=fun p:U32 × u256_math.U256Muldiv =>
      p.1.val=32∧z141 p.2=z141 w/2^64 ∧
      ∀ j,j< 4→z144 p.2 j=if j< 3 then z144 w (j+1) else 0)
  · rintro ⟨shift,result⟩ hinv
    unfold u256_math.U256Muldiv.shift_right_loop0.body
    have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s16:=@z117
    have s5:=@z36
    have s2:=@z10
    step*
    · rcases hinv with ⟨hshift,rfl⟩|⟨hshift,hval,hwords⟩
      · show ((shift_amount1.val=96∧result1=result) ∨
            (shift_amount1.val=32∧z141 result1=z141 result/2^64 ∧
              ∀ j,j< 4→z144 result1 j=if j< 3 then z144 result (j+1) else 0)) ∧
            shift_amount1.val< shift.val
        refine ⟨Or.inr ⟨?_,result1_post,result1_post1⟩,?_⟩
        · have hres:u256_math.U64_RESOLUTION.val=64:=by
            unfold u256_math.U64_RESOLUTION;rfl
          have hs:shift.val=96:=hshift
          omega
        · have hres:u256_math.U64_RESOLUTION.val=64:=by
            unfold u256_math.U64_RESOLUTION;rfl
          have hs:shift.val=96:=hshift
          omega
      · rename_i hge
        exfalso
        have hres:u256_math.U64_RESOLUTION.val=64:=by
          unfold u256_math.U64_RESOLUTION;rfl
        scalar_tac
    · rcases hinv with ⟨hshift,rfl⟩|⟨hshift,hval,hwords⟩
      · rename_i hnge
        exfalso
        have hres:u256_math.U64_RESOLUTION.val=64:=by
          unfold u256_math.U64_RESOLUTION;rfl
        scalar_tac
      · exact ⟨hshift,hval,hwords⟩
  · exact hinv
theorem z80
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) iter
   ⦃(o:Option Usize)
      (iter1:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) =>
      if iter.iter.start.val< iter.iter.end.val then
        ∃ i,o=some i∧i.val=iter.iter.end.val-1 ∧
          iter1.iter.start=iter.iter.start ∧
          iter1.iter.end.val=iter.iter.end.val-1
      else o=none∧iter1=iter⦄:=by
  by_cases h:iter.iter.start.val< iter.iter.end.val
  · simp only [h,↓reduceIte]
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    change (do
      let (o,it) ← core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
        core.iter.range.StepUsize iter.iter
      ok (o,({ iter:=it }:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))))⦃(o:Option Usize) (iter1:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) =>
      ∃ i,o=some i∧i.val=iter.iter.end.val-1 ∧
        iter1.iter.start=iter.iter.start ∧
        iter1.iter.end.val=iter.iter.end.val-1⦄
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp [core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt,h,
      core.iter.range.UScalarStep.backward_checked]
    simp [show 1≤ iter.iter.end.val by omega]
  · simp only [h,↓reduceIte]
    unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
    change (do
      let (o,it) ← core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
        core.iter.range.StepUsize iter.iter
      ok (o,({ iter:=it }:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))))⦃(o:Option Usize) (iter1:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))=>o=none∧iter1=iter⦄
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp [core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.cmp.PartialOrdUsize,core.cmp.impls.PartialOrdUsize.lt,h]
set_option maxRecDepth 1000000 in
theorem z20 (w:u256_math.U256Muldiv)
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val≤ 4)
    (hinv:∀ j,iter.iter.end.val≤ j→j< 4→z144 w j=0) :
    u256_math.U256Muldiv.num_words_loop iter w.items
     ⦃n=>n.val≤ 4∧(∀ j,n.val≤ j→j< 4→z144 w j=0) ∧
        (n.val=0∨z144 w (n.val-1)≠ 0)⦄:=by
  unfold u256_math.U256Muldiv.num_words_loop
  apply loop.spec_decr_nat
    (measure:=fun iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) =>
      iter.iter.end.val)
    (inv:=fun iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) =>
      iter.iter.start.val=0∧iter.iter.end.val≤ 4 ∧
      ∀ j,iter.iter.end.val≤ j→j< 4→z144 w j=0)
    (post:=fun n:Usize=>n.val≤ 4 ∧
      (∀ j,n.val≤ j→j< 4→z144 w j=0) ∧
      (n.val=0∨z144 w (n.val-1)≠ 0))
  · intro iter hinv
    unfold u256_math.U256Muldiv.num_words_loop.body
    have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s16:=@z117
    have s5:=@z36
    have s2:=@z10
    have s9:=@z80
    step*
    · by_cases hlt:iter.iter.start.val< iter.iter.end.val
      · simp only [hlt,↓reduceIte] at o_post
        obtain ⟨i,ho,-⟩:=o_post
        simp_all
      · have hend0:iter.iter.end.val=0:=by
          have h0:=hinv.1
          omega
        refine ⟨by decide,?_,Or.inl rfl⟩
        intro j hj hj4
        exact hinv.2.2 j (by omega) hj4
    · by_cases hlt:iter.iter.start.val< iter.iter.end.val
      · simp only [hlt,↓reduceIte] at o_post
        obtain ⟨i',ho,hi,hstart1,hend1⟩:=o_post
        have hii:i=i':=by simp_all
        subst hii
        have hlen:w.items.length=4:=w.items.property
        rw [hlen]
        have hle:=hinv.2.1
        omega
      · simp only [hlt,↓reduceIte] at o_post
        simp_all
    · by_cases hlt:iter.iter.start.val< iter.iter.end.val
      · simp only [hlt,↓reduceIte] at o_post
        obtain ⟨i',ho,hi,hstart1,hend1⟩:=o_post
        have hii:i=i':=by simp_all
        subst hii
        have hle:=hinv.2.1
        have hi3:i.val≤ 3:=by omega
        scalar_tac
      · simp only [hlt,↓reduceIte] at o_post
        simp_all
    · by_cases hlt:iter.iter.start.val< iter.iter.end.val
      · simp only [hlt,↓reduceIte] at o_post
        obtain ⟨i',ho,hi,hstart1,hend1⟩:=o_post
        have hii:i=i':=by simp_all
        subst hii
        have hle:=hinv.2.1
        have hi2:i2.val=iter.iter.end.val:=by
          rw [i2_post]
          omega
        have hlen:w.items.val.length=4:=w.items.property
        have hword:z144 w i.val=i1.val:=by
          have hlt4:i.val< w.items.val.length:=by omega
          unfold z144
          rw [List.getD_eq_getElem (l:=w.items.val) (d:=0#u64) hlt4,← i1_post]
        have hne:i1.val≠ 0:=by
          rename_i hbne
          simp only [bne_iff_ne,ne_eq] at hbne
          intro h0
          apply hbne
          exact UScalar.eq_of_val_eq h0
        refine ⟨by omega,?_,Or.inr ?_⟩
        · intro j hj hj4
          exact hinv.2.2 j (by omega) hj4
        · have hsub:i2.val-1=i.val:=by omega
          rw [hsub,hword]
          exact hne
      · simp only [hlt,↓reduceIte] at o_post
        simp_all
    · by_cases hlt:iter.iter.start.val< iter.iter.end.val
      · simp only [hlt,↓reduceIte] at o_post
        obtain ⟨i',ho,hi,hstart1,hend1⟩:=o_post
        have hii:i=i':=by simp_all
        subst hii
        have hle:=hinv.2.1
        have hlen:w.items.val.length=4:=w.items.property
        have hword:z144 w i.val=i1.val:=by
          have hlt4:i.val< w.items.val.length:=by omega
          unfold z144
          rw [List.getD_eq_getElem (l:=w.items.val) (d:=0#u64) hlt4,← i1_post]
        have hzero:i1.val=0:=by simp_all
        refine ⟨?_,by omega,?_,by omega⟩
        · rw [hstart1]
          exact hinv.1
        · intro j hj hj4
          by_cases hji:j=i.val
          · subst hji
            rw [hword,hzero]
          · exact hinv.2.2 j (by omega) hj4
      · simp only [hlt,↓reduceIte] at o_post
        simp_all
  · exact ⟨hstart,hend,hinv⟩
theorem z71 (w:u256_math.U256Muldiv) :
    u256_math.U256Muldiv.num_words w
     ⦃n=>n.val≤ 4∧(∀ j,n.val≤ j→j< 4→z144 w j=0) ∧
        (n.val=0∨z144 w (n.val-1)≠ 0)⦄:=by
  unfold u256_math.U256Muldiv.num_words
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  step*
  apply z20<;>simp_all
theorem z31 (w:u256_math.U256Muldiv)
    (h:z141 w< 2^128) :
    u256_math.U256Muldiv.try_into_u128 w
     ⦃r=>∃ x,r=core.result.Result.Ok x∧x.val=z141 w⦄:=by
  unfold u256_math.U256Muldiv.try_into_u128
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  step*
  · exfalso
    rename_i hgt
    have hv:=z115 w
    have hle:=i_post
    have hwords:=i_post1
    have hne:=i_post2
    have hgt':2< i.val:=hgt
    rcases hne with h0|hne
    · omega
    · have hw2:z144 w 2=0:=by
        by_contra hc
        have:1≤ z144 w 2:=Nat.pos_of_ne_zero hc
        nlinarith [hv,h]
      have hw3:z144 w 3=0:=by
        by_contra hc
        have:1≤ z144 w 3:=Nat.pos_of_ne_zero hc
        nlinarith [hv,h]
      rcases (by omega:i.val=3∨i.val=4) with hi|hi<;>rw [hi] at hne <;>
        simp [hw2,hw3] at hne
  · have hres:u256_math.U64_RESOLUTION.val=64:=by
      unfold u256_math.U64_RESOLUTION;rfl
    omega
  · refine ⟨i6,rfl,?_⟩
    have hv:=z115 w
    have hle:i.val≤ 2:=by
      rename_i hngt
      have:¬ 2< i.val:=by scalar_tac
      omega
    have hw2:z144 w 2=0:=i_post1 2 hle (by norm_num)
    have hw3:z144 w 3=0:=i_post1 3 (by omega) (by norm_num)
    have hword1:i1.val=z144 w 1:=by
      rw [i1_post]
      unfold z144
      rw [List.getD_eq_getElem (l:=w.items.val) (d:=0#u64)
        (by have hlen:w.items.val.length=4:=w.items.property;omega)]
    have hword0:i4.val=z144 w 0:=by
      rw [i4_post]
      unfold z144
      rw [List.getD_eq_getElem (l:=w.items.val) (d:=0#u64)
        (by have hlen:w.items.val.length=4:=w.items.property;omega)]
    have hi2:i2.val=z144 w 1:=by
      rw [i2_post]
      simp [hword1]
    have hi5:i5.val=z144 w 0:=by
      rw [i5_post]
      simp [hword0]
    have hi3:i3.val=z144 w 1*2^64:=by
      have hres:u256_math.U64_RESOLUTION.val=64:=by
        unfold u256_math.U64_RESOLUTION;rfl
      rw [i3_post,hi2,hres,Nat.shiftLeft_eq]
      have hb:=z134 w 1
      simp only [U128.size,U128.numBits,UScalarTy.U128_numBits_eq]
      omega
    have hi6:i6.val=z144 w 1*2^64+z144 w 0:=by
      rw [i6_post]
      change i3.val ||| i5.val=z144 w 1*2^64+z144 w 0
      rw [hi3,hi5]
      exact z69 _ _ (z134 w 0)
    rw [hi6,hv,hw2,hw3]
    ring
theorem z21 (w:u256_math.U256Muldiv) :
    u256_math.U256Muldiv.shift_right w 96#u32
     ⦃w'=>z141 w'=z141 w/2^96⦄:=by
  unfold u256_math.U256Muldiv.shift_right
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  have s4:=@z31
  step*
  · exact w
  · have hres:u256_math.U64_RESOLUTION.val=64:=by
      unfold u256_math.U64_RESOLUTION;rfl
    have hi:i.val=4:=by
      rw [i_post]
      simp [u256_math.NUM_WORDS]
    scalar_tac
  · exfalso
    rename_i hge
    have hres:u256_math.U64_RESOLUTION.val=64:=by
      unfold u256_math.U64_RESOLUTION;rfl
    have hi:i.val=4:=by
      rw [i_post]
      simp [u256_math.NUM_WORDS]
    scalar_tac
  · exact Or.inl ⟨rfl,result_post⟩
  · have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s8:=@z79
    have s16:=@z117
    have s5:=@z36
    have s2:=@z10
    have s0:=@z8
    have s1:=@z9
    have s9:=@z80
    have s7:=@z71
    have s4:=@z31
    step*
    · exact result1
    · simp [u256_math.NUM_WORDS] at i2_post ⊢
      omega
    · intro j hj
      simp
    · have s14:=@z93
      have s13:=@z94
      have s11:=@z95
      have s18:=@z132
      have s19:=@z133
      have s15:=@z113
      have s17:=@z122
      have s8:=@z79
      have s16:=@z117
      have s5:=@z36
      have s2:=@z10
      have s0:=@z8
      have s1:=@z9
      have s9:=@z80
      have s7:=@z71
      have s4:=@z31
      step*
      have hval1:z141 result1=z141 w/2^64:=shift_amount1_post1
      have hwords1:=shift_amount1_post2
      have hlt:z141 result1< 2^192:=by
        rw [hval1]
        have:=z116 w
        omega
      have hw3:i3.val=0:=by
        have h1:i3.val=z144 result2 3:=by
          rw [i3_post]
          unfold z144
          rw [List.getD_eq_getElem (l:=result2.items.val) (d:=0#u64)
            (by have hlen:result2.items.val.length=4:=result2.items.property;omega)]
        rw [h1,result2_post 3 (by norm_num)]
        simp [hwords1 3 (by norm_num)]
      have hi4:i4.val=0:=by
        rw [i4_post,hw3]
        simp
      have hfinal:∀ j,j< 4→z144 { items:=a } j =
          if j< 3 then ((z141 result1/2^32)/2^(64*j)) % 2^64 else 0:=by
        intro j hj
        have ha:({ items:=a }:u256_math.U256Muldiv).items.val =
            result2.items.val.set 3 i4:=by simp [a_post,Array.set]
        have hset:=z37 (w:=result2) (w':={ items:=a })
          (k:=3) (v:=i4) ha (by norm_num) j hj
        rw [hset]
        by_cases hj3:j=3
        · simp [hj3,hi4]
        · have hjlt:j< 3:=by omega
          simp [hj3,hjlt,result2_post j hj]
      rw [z60 (hfinal 0 (by norm_num)) (hfinal 1 (by norm_num))
        (hfinal 2 (by norm_num)) (hfinal 3 (by norm_num))]
      simp only [show (0:Nat)< 3 by norm_num,show (1:Nat)< 3 by norm_num,
        show (2:Nat)< 3 by norm_num,show ¬ (3:Nat)< 3 by norm_num,↓reduceIte]
      have hy:z141 result1/2^32< 2^160:=by omega
      have hdecomp:z141 result1/2^32 =
          (z141 result1/2^32) % 2^64 +
          ((z141 result1/2^32)/2^64) % 2^64*2^64 +
          ((z141 result1/2^32)/2^128) % 2^64*2^128:=by omega
      norm_num only [Nat.reduceMul,Nat.reducePow]
      simp only [Nat.div_one,add_zero]
      omega
theorem z38 (a b:U128)
    (h:(a.val*b.val)/2^96< 2^128) :
    tick_math.mul_shift_96 a b
     ⦃r=>r.val=(a.val*b.val)/2^96⦄:=by
  unfold tick_math.mul_shift_96
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  have s4:=@z31
  have s3:=@z21
  step*
def z145:Nat→Nat
 | 0 =>79232123823359799118286999567
 | 1 =>79236085330515764027303304731
 | 2 =>79244008939048815603706035061
 | 3 =>79259858533276714757314932305
 | 4 =>79291567232598584799939703904
 | 5 =>79355022692464371645785046466
 | 6 =>79482085999252804386437311141
 | 7 =>79736823300114093921829183326
 | 8 =>80248749790819932309965073892
 | 9 =>81282483887344747381513967011
 | 10 =>83390072131320151908154831281
 | 11 =>87770609709833776024991924138
 | 12 =>97234110755111693312479820773
 | 13 =>119332217159966728226237229890
 | 14 =>179736315981702064433883588727
 | 15 =>407748233172238350107850275304
 | 16 =>2098478828474011932436660412517
 | 17 =>55581415166113811149459800483533
 | 18 =>38992368544603139932233054999993551
 | _ =>0
def z146:Nat→Nat
 | 0 =>18445821805675392311
 | 1 =>18444899583751176498
 | 2 =>18443055278223354162
 | 3 =>18439367220385604838
 | 4 =>18431993317065449817
 | 5 =>18417254355718160513
 | 6 =>18387811781193591352
 | 7 =>18329067761203520168
 | 8 =>18212142134806087854
 | 9 =>17980523815641551639
 | 10 =>17526086738831147013
 | 11 =>16651378430235024244
 | 12 =>15030750278693429944
 | 13 =>12247334978882834399
 | 14 =>8131365268884726200
 | 15 =>3584323654723342297
 | 16 =>696457651847595233
 | 17 =>26294789957452057
 | 18 =>37481735321082
 | _ =>0
def z124:Nat→Nat→Nat
 | 0,n =>if n.testBit 0 then z145 0 else 2^96
 | s+1,n =>if n.testBit (s+1) then z124 s n*z145 (s+1)/2^96
      else z124 s n
def z125:Nat→Nat→Nat
 | 0,n =>if n.testBit 0 then z146 0 else 2^64
 | s+1,n =>if n.testBit (s+1) then z125 s n*z146 (s+1)/2^64
      else z125 s n
def z126 (n:Nat):Nat:=z124 18 n/2^32
def z127 (n:Nat):Nat:=z125 18 n
theorem z135 {k:Nat} (hk:k≤ 18):2^96≤ z145 k:=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
    k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 ∨
    k=15∨k=16∨k=17∨k=18) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem z136 {k:Nat} (hk:k≤ 18):z146 k≤ 2^64:=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
    k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 ∨
    k=15∨k=16∨k=17∨k=18) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem z72 {s n m:Nat}
    (h:∀ j,j≤ s→n.testBit j=m.testBit j) :
    z124 s n=z124 s m:=by
  induction s with
 | zero =>simp [z124,h 0 (by norm_num)]
 | succ s ih  =>
    have ih':=ih (fun j hj=>h j (by omega))
    simp [z124,h (s+1) (by omega),ih']
theorem z73 {s n m:Nat}
    (h:∀ j,j≤ s→n.testBit j=m.testBit j) :
    z125 s n=z125 s m:=by
  induction s with
 | zero =>simp [z125,h 0 (by norm_num)]
 | succ s ih  =>
    have ih':=ih (fun j hj=>h j (by omega))
    simp [z125,h (s+1) (by omega),ih']
theorem z107 {s n:Nat} (hs:s≤ 18):2^96≤ z124 s n:=by
  induction s with
 | zero  =>
    simp only [z124]
    split
    · exact z135 (by norm_num)
    · exact le_rfl
 | succ s ih  =>
    have ih':=ih (by omega)
    simp only [z124]
    split
    · apply Nat.le_div_iff_mul_le (by positivity:0< 2^96) |>.mpr
      exact Nat.mul_le_mul ih' (z135 (by omega))
    · exact ih'
theorem z108 {s n:Nat} (hs:s≤ 18):z125 s n≤ 2^64:=by
  induction s with
 | zero  =>
    simp only [z125]
    split
    · exact z136 (by norm_num)
    · exact le_rfl
 | succ s ih  =>
    have ih':=ih (by omega)
    simp only [z125]
    split
    · apply Nat.div_le_iff_le_mul (by positivity:0< 2^64) |>.mpr
      have hmul:=Nat.mul_le_mul ih' (z136 (by omega))
      omega
    · exact ih'
theorem z22 {s n:Nat} (hs:s< 18) :
    z124 s n≤ z124 (s+1) n:=by
  simp only [z124]
  split
  · apply Nat.le_div_iff_mul_le (by positivity:0< 2^96) |>.mpr
    exact Nat.mul_le_mul_left _ (z135 (by omega))
  · exact le_rfl
theorem z23 {s t n:Nat} (hst:s≤ t) (ht:t≤ 18) :
    z124 s n≤ z124 t n:=by
  induction t with
 | zero =>simp at hst;subst hst;exact le_rfl
 | succ t ih  =>
    rcases Nat.eq_or_lt_of_le hst with rfl|hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega))
        (z22 (by omega))
theorem z96 {x y c g:Nat} (h:x+g≤ y) (hc:2^96≤ c) :
    x*c/2^96+g≤ y*c/2^96:=by
  have h1:x*c+g*2^96≤ y*c:=by
    calc x*c+g*2^96≤ x*c+g*c:=by
          exact Nat.add_le_add_left (Nat.mul_le_mul_left g hc) _
      _=(x+g)*c:=by ring
      _≤ y*c:=Nat.mul_le_mul_right c h
  have h2:(x*c+g*2^96)/2^96≤ y*c/2^96 :=
    Nat.div_le_div_right h1
  rw [mul_comm g (2^96),Nat.add_mul_div_left _ _ (by positivity:0< 2^96)] at h2
  exact h2
theorem z39 (n j:Nat) :
    n.testBit j=decide ((n/2^j) % 2=1):=by
  simp only [Nat.testBit,Nat.shiftRight_eq_div_pow]
  by_cases hx:(n/2^j) % 2=1<;>simp [hx]
theorem z61 {n:Nat} (hn:0< n) :
    ∃ k h,n=(2*h+1)*2^k:=by
  induction n using Nat.strong_induction_on with
 | _ n ih  =>
    by_cases hodd:Odd n
    · obtain ⟨h,rfl⟩:=hodd
      exact ⟨0,h,by simp⟩
    · obtain ⟨m,rfl⟩:∃ m,n=2*m:=by
        refine ⟨n/2,?_⟩
        have h1:=Nat.div_add_mod n 2
        have h2:=Nat.mod_lt n (by norm_num:0< 2)
        rw [Nat.odd_iff] at hodd
        omega
      have hm:0< m:=by omega
      obtain ⟨k,h,hk⟩:=ih m (by omega) hm
      refine ⟨k+1,h,?_⟩
      rw [hk,pow_succ]
      ring
theorem z13 (h:Nat) :
    ∀ k j,((2*h+1)*2^k).testBit j =
      if j< k then false else if j=k then true
      else (2*h+1).testBit (j-k):=by
  intro k
  induction k with
 | zero  =>
    intro j
    cases j with
   | zero =>simp
   | succ j =>simp
 | succ k ih  =>
    intro j
    have heq:(2*h+1)*2^(k+1)=2*((2*h+1)*2^k):=by
      rw [pow_succ];ring
    rw [heq]
    cases j with
   | zero  =>
      simp [z39]
   | succ j  =>
      have hbit:(2*((2*h+1)*2^k)).testBit (j+1) =
          ((2*h+1)*2^k).testBit j:=by
        rw [Nat.testBit_add_one]
        congr 1
        omega
      rw [hbit,ih j]
      split_ifs with h1 h2 h3 h4<;>simp_all<;>omega
theorem z4 (h:Nat) :
    ∀ k j,((2*h+1)*2^k-1).testBit j =
      if j< k then true else if j=k then false
      else (2*h).testBit (j-k):=by
  intro k
  induction k with
 | zero  =>
    intro j
    have heq:(2*h+1)*2^0-1=2*h:=by simp
    rw [heq]
    cases j with
   | zero =>simp [z39]
   | succ j =>simp
 | succ k ih  =>
    intro j
    have hpos:0< (2*h+1)*2^k:=by positivity
    have heq:(2*h+1)*2^(k+1)-1 =
        2*((2*h+1)*2^k-1)+1:=by
      rw [pow_succ]
      have:(2*h+1)*(2^k*2)=2*((2*h+1)*2^k):=by ring
      omega
    rw [heq]
    cases j with
   | zero =>simp [z39]
   | succ j  =>
      have hbit:(2*((2*h+1)*2^k-1)+1).testBit (j+1) =
          ((2*h+1)*2^k-1).testBit j:=by
        rw [Nat.testBit_add_one]
        congr 1
        omega
      rw [hbit,ih j]
      split_ifs with h1 h2 h3 h4<;>simp_all<;>omega
theorem z50 {k h t j:Nat} (ht:t+1=(2*h+1)*2^k)
    (hj:k< j):t.testBit j=(t+1).testBit j:=by
  have ht':t=(2*h+1)*2^k-1:=by omega
  have e0:(2*h+1)*2^k-1+1=(2*h+1)*2^k:=by
    have:0< (2*h+1)*2^k:=by positivity
    omega
  rw [ht',e0,z4,z13]
  simp only [show ¬ j< k by omega,show ¬ j=k by omega,↓reduceIte]
  obtain ⟨d,rfl⟩:∃ d,j=k+d+1:=⟨j-k-1,by omega⟩
  have e1:k+d+1-k=d+1:=by omega
  rw [e1,Nat.testBit_add_one,Nat.testBit_add_one]
  congr 1<;>omega
def z128 (k:Nat):Nat :=
  if k=0 then 2^96 else z124 (k-1) (2^k-1)
theorem z97 {k:Nat} (hk:k≤ 18) :
    z128 k+2^32< z145 k:=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
    k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 ∨
    k=15∨k=16∨k=17∨k=18) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem z81 (s:Nat):z124 s 0=2^96:=by
  induction s with
 | zero =>simp [z124]
 | succ s ih =>simp [z124,ih]
theorem z40 {k h t:Nat} (ht:t+1=(2*h+1)*2^k) :
    z124 k t=z128 k∧z124 k (t+1)=z145 k:=by
  have ht':t=(2*h+1)*2^k-1:=by omega
  cases k with
 | zero  =>
    constructor
    · simp only [z128,↓reduceIte]
      simp [z124,ht',z4]
    · simp [z124,ht,z13]
 | succ k  =>
    constructor
    · have hbit:t.testBit (k+1)=false:=by
        rw [ht',z4]
        simp
      have hcong:z124 k t=z124 k (2^(k+1)-1):=by
        apply z72
        intro j hj
        have hjk:j< k+1:=by omega
        rw [ht',z4]
        have h2:(2^(k+1)-1)=(2*0+1)*2^(k+1)-1:=by ring
        rw [h2,z4]
        simp [hjk]
      simp only [z128,show ¬ (k+1=0) by omega,↓reduceIte,
        Nat.add_sub_cancel]
      simp only [z124,hbit,Bool.false_eq_true,↓reduceIte]
      exact hcong
    · have hbit:(t+1).testBit (k+1)=true:=by
        rw [ht,z13]
        simp
      have hcong:z124 k (t+1)=2^96:=by
        have:z124 k (t+1)=z124 k 0:=by
          apply z72
          intro j hj
          have hjk:j< k+1:=by omega
          rw [ht,z13]
          simp [hjk]
        rw [this,z81]
      simp only [z124,hbit,↓reduceIte,hcong]
      rw [Nat.mul_div_cancel_left _ (by positivity:0< 2^96)]
theorem z24 {k t g:Nat}
    (hbase:z124 k t+g≤ z124 k (t+1))
    (hbits:∀ j,k< j→t.testBit j=(t+1).testBit j) :
    ∀ s,k≤ s→s≤ 18→z124 s t+g≤ z124 s (t+1):=by
  intro s
  induction s with
 | zero  =>
    intro hk _
    have:k=0:=by omega
    subst this
    exact hbase
 | succ s ih  =>
    intro hk hs
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · exact hbase
    · have ih':=ih (by omega) (by omega)
      have hbit:t.testBit (s+1)=(t+1).testBit (s+1) :=
        hbits (s+1) (by omega)
      simp only [z124,← hbit]
      split
      · exact z96 ih' (z135 (by omega))
      · exact ih'
theorem z41 {t:Nat} (ht:t< 443636) :
    ∃ g,2^32< g∧z124 18 t+g≤ z124 18 (t+1):=by
  obtain ⟨k,h,hk⟩:=z61 (show 0< t+1 by omega)
  have hk18:k≤ 18:=by
    by_contra hc
    have h1:2^19≤ 2^k:=Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2:2^k≤ t+1:=by
      rw [hk]
      exact Nat.le_mul_of_pos_left _ (by omega)
    norm_num at h1
    omega
  obtain ⟨h1,h2⟩:=z40 hk
  refine ⟨z145 k-z128 k,by have:=z97 hk18;omega,?_⟩
  apply z24 _ (fun j hj=>z50 hk hj) 18 hk18 le_rfl
  rw [h1,h2]
  have:=z97 hk18
  omega
theorem z14 {t:Nat} (ht:t< 443636) :
    z126 t< z126 (t+1):=by
  obtain ⟨g,hg,hgap⟩:=z41 ht
  simp only [z126]
  omega
theorem z62 {n m:Nat} (h:n≤ m) (hm:m≤ 443636) :
    z124 18 n≤ z124 18 m:=by
  induction m,h using Nat.le_induction with
 | base =>exact le_rfl
 | succ m hm ih  =>
    have ih':=ih (by omega)
    obtain ⟨g,hg,hgap⟩:=z41 (by omega:m< 443636)
    omega
theorem z25 {n m:Nat} (h:n< m) (hm:m≤ 443636) :
    z126 n< z126 m:=by
  obtain ⟨d,rfl⟩:∃ d,m=n+1+d:=⟨m-n-1,by omega⟩
  induction d with
 | zero =>simpa using z14 (by omega:n< 443636)
 | succ d ih  =>
    have ih':z126 n< z126 (n+1+d):=ih (by omega) (show n+1+d≤ 443636 by omega)
    have hstep:=z14 (by omega:n+1+d< 443636)
    have e:n+1+(d+1)=(n+1+d)+1:=by omega
    rw [e]
    exact lt_trans ih' hstep
theorem z63 {s n:Nat} (hs:s≤ 18) (hn:n≤ 443636) :
    z124 s n≤ z124 18 443636 :=
  le_trans (z23 hs le_rfl) (z62 hn le_rfl)
theorem z42:z124 18 443636< 2^128:=by decide
def z129 (k:Nat):Nat :=
  if k=0 then 2^64 else z125 (k-1) (2^k-1)
theorem z82 (s:Nat):z125 s 0=2^64:=by
  induction s with
 | zero =>simp [z125]
 | succ s ih =>simp [z125,ih]
theorem z43 {k h a:Nat} (ha:a=(2*h+1)*2^k) :
    z125 k a=z146 k∧z125 k (a-1)=z129 k:=by
  have ha':a-1=(2*h+1)*2^k-1:=by rw [ha]
  cases k with
 | zero  =>
    constructor
    · simp [z125,ha,z13]
    · simp only [z129,↓reduceIte]
      simp [z125,ha',z4]
 | succ k  =>
    constructor
    · have hbit:a.testBit (k+1)=true:=by
        rw [ha,z13]
        simp
      have hcong:z125 k a=2^64:=by
        have h0:z125 k a=z125 k 0:=by
          apply z73
          intro j hj
          have hjk:j< k+1:=by omega
          rw [ha,z13]
          simp [hjk]
        rw [h0,z82]
      simp only [z125,hbit,↓reduceIte,hcong]
      rw [Nat.mul_div_cancel_left _ (by positivity:0< 2^64)]
    · have hbit:(a-1).testBit (k+1)=false:=by
        rw [ha',z4]
        simp
      have hcong:z125 k (a-1)=z125 k (2^(k+1)-1):=by
        apply z73
        intro j hj
        have hjk:j< k+1:=by omega
        rw [ha',z4]
        have h2:(2^(k+1)-1)=(2*0+1)*2^(k+1)-1:=by ring
        rw [h2,z4]
        simp [hjk]
      simp only [z129,show ¬ (k+1=0) by omega,↓reduceIte,
        Nat.add_sub_cancel]
      simp only [z125,hbit,Bool.false_eq_true,↓reduceIte]
      exact hcong
theorem z51 {k:Nat} (hk:k≤ 18) :
    100004*z146 k≤ 100000*z129 k:=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
    k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 ∨
    k=15∨k=16∨k=17∨k=18) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem z98 {x y d e:Nat}
    (hinv:100004*x≤ 100000*y+100000*e) (hd:d≤ 2^64) :
    100004*(x*d/2^64)≤ 100000*(y*d/2^64)+100000*(e+1):=by
  apply Nat.le_of_mul_le_mul_left (c:=2^64) _ (by positivity)
  have h1:2^64*(x*d/2^64)≤ x*d:=Nat.mul_div_le _ _
  have h2:y*d+1≤ 2^64*(y*d/2^64+1):=by
    have hdm:=Nat.div_add_mod (y*d) (2^64)
    have hmod:=Nat.mod_lt (y*d) (by positivity:0< 2^64)
    nlinarith [hdm,hmod]
  have hinv_mul:100004*(x*d)≤ 100000*(y*d)+100000*(e*d):=by
    have hmul:=Nat.mul_le_mul_right d hinv
    nlinarith [hmul]
  have hed:e*d≤ e*2^64:=Nat.mul_le_mul_left e hd
  nlinarith [h1,h2,hinv_mul,hed]
theorem z26 {k a:Nat}
    (hbase:100004*z125 k a≤ 100000*z125 k (a-1))
    (hbits:∀ j,k< j→a.testBit j=(a-1).testBit j) :
    ∀ s,k≤ s→s≤ 18 →
      100004*z125 s a≤ 100000*z125 s (a-1)+100000*(s-k):=by
  intro s
  induction s with
 | zero  =>
    intro hk _
    have:k=0:=by omega
    subst this
    simpa using hbase
 | succ s ih  =>
    intro hk hs
    rcases Nat.eq_or_lt_of_le hk with rfl|hlt
    · simpa using hbase
    · have ih':=ih (by omega) (by omega)
      have hbit:a.testBit (s+1)=(a-1).testBit (s+1) :=
        hbits (s+1) (by omega)
      have e:s+1-k=(s-k)+1:=by omega
      rw [e]
      simp only [z125,← hbit]
      split
      · exact z98 ih' (z136 (by omega))
      · omega
def z147:Nat→Nat
 | 0 =>1001|1=>1001|2=>1001|3=>1001|4=>1001
 | 5 =>1002|6=>1004|7=>1007|8=>1013|9=>1026
 | 10 =>1053|11=>1108|12=>1228|13=>1507|14=>2269
 | 15 =>5147|16=>26487|17=>701537|18=>492152883
 | _ =>1000
def z137:Nat→Nat→Nat
 | 0,a =>if a.testBit 0 then z147 0 else 1
 | s+1,a =>z137 s a*(if a.testBit (s+1) then z147 (s+1) else 1)
def z142:Nat→Nat→Nat
 | 0,a =>if a.testBit 0 then 1 else 0
 | s+1,a =>z142 s a+(if a.testBit (s+1) then 1 else 0)
def z138:Nat→Nat
 | 0 =>max (z147 0) 1000
 | s+1 =>z138 s*max (z147 (s+1)) 1000
theorem z99 (k:Nat):1000≤ z147 k:=by
  unfold z147
  split<;>norm_num
theorem z52 {k:Nat} (hk:k≤ 18) :
    1000*2^64≤ z147 k*z146 k:=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
    k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 ∨
    k=15∨k=16∨k=17∨k=18) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>decide
theorem z118 (s a:Nat):z142 s a≤ s+1:=by
  induction s with
 | zero =>simp [z142];split<;>omega
 | succ s ih  =>
    simp only [z142]
    split<;>omega
theorem z32 (s a:Nat) :
    z137 s a*1000^((s+1)-z142 s a)≤ z138 s:=by
  induction s with
 | zero  =>
    simp only [z137,z142,z138]
    split<;>simp
 | succ s ih  =>
    by_cases hbit:a.testBit (s+1)=true
    · have e1:(s+1+1)-z142 (s+1) a=(s+1)-z142 s a:=by
        simp only [z142,hbit,↓reduceIte]
        have:=z118 s a
        omega
      simp only [z137,hbit,↓reduceIte,z138]
      rw [e1]
      calc z137 s a*z147 (s+1)*1000^((s+1)-z142 s a)
         =(z137 s a*1000^((s+1)-z142 s a))*z147 (s+1):=by
            ring
        _≤ z138 s*max (z147 (s+1)) 1000 :=
            Nat.mul_le_mul ih (le_max_left _ _)
    · have hbit':a.testBit (s+1)=false:=by
        cases hb:a.testBit (s+1) with
       | false =>rfl
       | true =>exact absurd hb hbit
      have e1:(s+1+1)-z142 (s+1) a =
          ((s+1)-z142 s a)+1:=by
        simp only [z142,hbit',Bool.false_eq_true,↓reduceIte,add_zero]
        have:=z118 s a
        omega
      simp only [z137,hbit',Bool.false_eq_true,↓reduceIte,mul_one,
        z138]
      rw [e1,pow_succ]
      calc z137 s a*(1000^((s+1)-z142 s a)*1000)
         =(z137 s a*1000^((s+1)-z142 s a))*1000:=by ring
        _≤ z138 s*max (z147 (s+1)) 1000 :=
            Nat.mul_le_mul ih (le_max_right _ _)
theorem z7 {s a:Nat} (hs:s≤ 18) :
    2^64*1000^(z142 s a)≤ (z125 s a+s)*z137 s a:=by
  induction s with
 | zero  =>
    simp only [z137,z142,z125]
    split
    · decide
    · simp
 | succ s ih  =>
    have ih':=ih (by omega)
    by_cases hbit:a.testBit (s+1)=true
    · have hr:1000*2^64≤ z147 (s+1)*z146 (s+1) :=
        z52 (by omega)
      have hr1:1000≤ z147 (s+1):=z99 _
      have ecnt:z142 (s+1) a=z142 s a+1:=by
        simp [z142,hbit]
      rw [ecnt,pow_succ]
      simp only [z125,z137,hbit,↓reduceIte]
      apply Nat.le_of_mul_le_mul_left (c:=2^64) _ (by positivity)
      have hdiv:z125 s a*z146 (s+1)+1 ≤
          2^64*(z125 s a*z146 (s+1)/2^64+1):=by
        have hdm:=Nat.div_add_mod (z125 s a*z146 (s+1)) (2^64)
        have hmod:=Nat.mod_lt (z125 s a*z146 (s+1))
          (by positivity:0< 2^64)
        nlinarith [hdm,hmod]
      have hA:z125 s a*z137 s a*(1000*2^64) ≤
          (z125 s a*z146 (s+1))*(z137 s a*z147 (s+1)):=by
        have hmul:=Nat.mul_le_mul_left (z125 s a*z137 s a) hr
        nlinarith [hmul]
      have hB:s*z137 s a*(1000*2^64) ≤
          s*2^64*(z137 s a*z147 (s+1)):=by
        have hmul:=Nat.mul_le_mul_left (s*z137 s a*2^64) hr1
        nlinarith [hmul]
      have hC:2^64*(2^64*1000^z142 s a*1000) ≤
          (z125 s a+s)*z137 s a*(1000*2^64):=by
        have hmul:=Nat.mul_le_mul_right (1000*2^64) ih'
        nlinarith [hmul]
      have hdivP:=Nat.mul_le_mul_right (z137 s a*z147 (s+1)) hdiv
      have hpow:1000^(z142 s a+1)=1000^z142 s a*1000 :=
        pow_succ _ _
      nlinarith [hdiv,hA,hB,hC,hdivP,hpow]
    · have hbit':a.testBit (s+1)=false:=by
        cases hb:a.testBit (s+1) with
       | false =>rfl
       | true =>exact absurd hb hbit
      have ecnt:z142 (s+1) a=z142 s a:=by
        simp [z142,hbit']
      rw [ecnt]
      simp only [z125,z137,hbit',Bool.false_eq_true,↓reduceIte,
        mul_one]
      have hmul:=Nat.mul_le_mul_right (z137 s a)
        (show z125 s a+s≤ z125 s a+(s+1) by omega)
      omega
theorem z109 {a:Nat} (ha:a≤ 443636) :
    450000< z125 18 a:=by
  have hinv:=z7 (s:=18) (a:=a) le_rfl
  have hprod:=z32 18 a
  have hcnt:=z118 18 a
  have hmul1:=Nat.mul_le_mul_right (1000^(19-z142 18 a)) hinv
  have hmul2:=Nat.mul_le_mul_left (z125 18 a+18) hprod
  have hpow:1000^z142 18 a*1000^(19-z142 18 a)=1000^19:=by
    rw [← pow_add]
    congr 1
    omega
  by_contra hc
  push Not at hc
  have hnum:(450018:Nat)*z138 18< 2^64*1000^19:=by decide
  nlinarith [hmul1,hmul2,hpow,hnum,
    Nat.mul_le_mul_right (z138 18)
      (show z125 18 a+18≤ 450018 by omega)]
theorem z15 {a:Nat} (ha:1≤ a) (ha2:a≤ 443636) :
    z127 a< z127 (a-1):=by
  obtain ⟨k,h,hk⟩:=z61 (show 0< a by omega)
  have hk18:k≤ 18:=by
    by_contra hc
    have h1:2^19≤ 2^k:=Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2:2^k≤ a:=by
      rw [hk]
      exact Nat.le_mul_of_pos_left _ (by omega)
    norm_num at h1
    omega
  obtain ⟨h1,h2⟩:=z43 hk
  have hbase:100004*z125 k a≤ 100000*z125 k (a-1):=by
    rw [h1,h2]
    exact z51 hk18
  have hbits:∀ j,k< j→a.testBit j=(a-1).testBit j:=by
    intro j hj
    have htb:=z50 (t:=a-1) (k:=k) (h:=h)
      (by omega) hj
    have e:a-1+1=a:=by omega
    rw [e] at htb
    exact htb.symm
  have hrel:=z26 hbase hbits 18 hk18 le_rfl
  have hgt:=z109 ha2
  simp only [z127]
  omega
theorem z27 {a b:Nat} (h:b< a) (ha:a≤ 443636) :
    z127 a< z127 b:=by
  obtain ⟨d,rfl⟩:∃ d,a=b+1+d:=⟨a-b-1,by omega⟩
  induction d with
 | zero  =>
    have e:b+1-1=b:=by omega
    have hstep:=z15 (a:=b+1) (by omega) (by omega)
    rwa [e] at hstep
 | succ d ih  =>
    have ih':z127 (b+1+d)< z127 b:=ih (by omega) (show b+1+d≤ 443636 by omega)
    have hstep:=z15 (a:=b+1+(d+1)) (by omega) (by omega)
    have e:b+1+(d+1)-1=b+1+d:=by omega
    rw [e] at hstep
    exact lt_trans hstep ih'
theorem z110 (n:Nat):2^64≤ z126 n:=by
  simp only [z126]
  have h:=z107 (s:=18) (n:=n) le_rfl
  omega
theorem z111 {a:Nat} (ha:1≤ a) (ha2:a≤ 443636) :
    z127 a< 2^64:=by
  have h:=z27 (a:=a) (b:=0) (by omega) ha2
  simp only [z127,z82] at h
  exact h
theorem z16 {tick mask:I32} {k:Nat}
    (h0:0≤ tick.val) (hmask:mask.bv.toNat=2^k) :
    ((tick &&& mask) != 0#i32)=tick.val.toNat.testBit k:=by
  have htoNat:tick.bv.toNat=tick.val.toNat:=by
    have hbv:tick.bv.toNat< 4294967296:=tick.bv.isLt
    have hval:tick.val=if 2*tick.bv.toNat< 2^32
        then (tick.bv.toNat:Int) else (tick.bv.toNat:Int)-2^32:=rfl
    split at hval<;>omega
  by_cases hb:tick.val.toNat.testBit k=true
  · have hne:(tick &&& mask).bv.toNat≠ 0:=by
      simp [IScalar.bv_and,BitVec.toNat_and,htoNat,hmask,
        Nat.and_two_pow,hb]
    have hne2:(tick &&& mask)≠ 0#i32:=by
      intro hcon
      apply hne
      rw [hcon]
      rfl
    simp [hne2,hb]
  · have hb':tick.val.toNat.testBit k=false:=by
      cases h:tick.val.toNat.testBit k with
     | false =>rfl
     | true =>exact absurd h hb
    have heq:(tick &&& mask).bv.toNat=0:=by
      simp [IScalar.bv_and,BitVec.toNat_and,htoNat,hmask,
        Nat.and_two_pow,hb']
    have heq2:(tick &&& mask)=0#i32:=by
      apply IScalar.eq_of_val_eq
      show (tick &&& mask).val=0
      change (if 2*(tick &&& mask).bv.toNat< 2^32
        then ((tick &&& mask).bv.toNat:Int)
        else ((tick &&& mask).bv.toNat:Int)-2^32)=0
      rw [heq]
      norm_num
    simp [heq2,hb']
set_option maxHeartbeats 10000000 in
theorem z0 {tick:I32}
    (h0:0≤ tick.val) (hhi:tick.val≤ 443636) :
    tick_math.get_sqrt_price_positive_tick tick
     ⦃p=>p.val=z126 tick.val.toNat⦄:=by
  set n:=tick.val.toNat with hn_def
  have hn:n≤ 443636:=by omega
  unfold tick_math.get_sqrt_price_positive_tick
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  have s4:=@z31
  have s3:=@z21
  have s6:=@z38
  step*
  have hbit0:(i != 0#i32)=n.testBit 0:=by
    have hi:i=tick &&& 1#i32:=by
      apply IScalar.eq_of_val_eq
      exact i_post
    rw [hi]
    exact z16 h0 (by decide)
  refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 0 n) ?_ ?_
  · by_cases hb:n.testBit 0=true
    · simp only [hbit0,hb,↓reduceIte,WP.spec_ok]
      simp only [z124,hb,↓reduceIte]
      rfl
    · have hb':n.testBit 0=false:=by
        cases h:n.testBit 0 with
       | false =>rfl
       | true =>exact absurd h hb
      simp only [hbit0,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
      simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
      rfl
  · intro ratio hratio
    have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s8:=@z79
    have s16:=@z117
    have s5:=@z36
    have s2:=@z10
    have s0:=@z8
    have s1:=@z9
    have s9:=@z80
    have s7:=@z71
    have s4:=@z31
    have s3:=@z21
    have s6:=@z38
    step*
    have hbit1:(i1 != 0#i32)=n.testBit 1:=by
      have hi:i1=tick &&& 2#i32:=by
        apply IScalar.eq_of_val_eq
        exact i1_post
      rw [hi]
      exact z16 h0 (by decide)
    refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 1 n) ?_ ?_
    · by_cases hb:n.testBit 1=true
      · simp only [hbit1,hb,↓reduceIte]
        refine WP.spec_mono (z38 ratio _ ?_) ?_
        · have hle:z124 1 n≤ z124 18 443636 :=
            z63 (by norm_num) hn
          have hlt:=z42
          rw [hratio]
          have heq:z124 1 n=z124 0 n*z145 1/2^96:=by
            rw [show z124 1 n=if n.testBit 1 then z124 0 n*z145 1/2^96 else z124 0 n from rfl,hb]
            simp
          exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
        · intro r hr
          rw [hr,hratio]
          have heq:z124 1 n=z124 0 n*z145 1/2^96:=by
            rw [show z124 1 n=if n.testBit 1 then z124 0 n*z145 1/2^96 else z124 0 n from rfl,hb]
            simp
          exact heq.symm
      · have hb':n.testBit 1=false:=by
          cases h:n.testBit 1 with
         | false =>rfl
         | true =>exact absurd h hb
        simp only [hbit1,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
        rw [hratio]
        simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
    · intro ratio1 hratio1
      have s14:=@z93
      have s13:=@z94
      have s11:=@z95
      have s18:=@z132
      have s19:=@z133
      have s15:=@z113
      have s17:=@z122
      have s8:=@z79
      have s16:=@z117
      have s5:=@z36
      have s2:=@z10
      have s0:=@z8
      have s1:=@z9
      have s9:=@z80
      have s7:=@z71
      have s4:=@z31
      have s3:=@z21
      have s6:=@z38
      step*
      have hbit2:(i2 != 0#i32)=n.testBit 2:=by
        have hi:i2=tick &&& 4#i32:=by
          apply IScalar.eq_of_val_eq
          exact i2_post
        rw [hi]
        exact z16 h0 (by decide)
      refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 2 n) ?_ ?_
      · by_cases hb:n.testBit 2=true
        · simp only [hbit2,hb,↓reduceIte]
          refine WP.spec_mono (z38 ratio1 _ ?_) ?_
          · have hle:z124 2 n≤ z124 18 443636 :=
              z63 (by norm_num) hn
            have hlt:=z42
            rw [hratio1]
            have heq:z124 2 n=z124 1 n*z145 2/2^96:=by
              rw [show z124 2 n=if n.testBit 2 then z124 1 n*z145 2/2^96 else z124 1 n from rfl,hb]
              simp
            exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
          · intro r hr
            rw [hr,hratio1]
            have heq:z124 2 n=z124 1 n*z145 2/2^96:=by
              rw [show z124 2 n=if n.testBit 2 then z124 1 n*z145 2/2^96 else z124 1 n from rfl,hb]
              simp
            exact heq.symm
        · have hb':n.testBit 2=false:=by
            cases h:n.testBit 2 with
           | false =>rfl
           | true =>exact absurd h hb
          simp only [hbit2,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
          rw [hratio1]
          simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
      · intro ratio2 hratio2
        have s14:=@z93
        have s13:=@z94
        have s11:=@z95
        have s18:=@z132
        have s19:=@z133
        have s15:=@z113
        have s17:=@z122
        have s8:=@z79
        have s16:=@z117
        have s5:=@z36
        have s2:=@z10
        have s0:=@z8
        have s1:=@z9
        have s9:=@z80
        have s7:=@z71
        have s4:=@z31
        have s3:=@z21
        have s6:=@z38
        step*
        have hbit3:(i3 != 0#i32)=n.testBit 3:=by
          have hi:i3=tick &&& 8#i32:=by
            apply IScalar.eq_of_val_eq
            exact i3_post
          rw [hi]
          exact z16 h0 (by decide)
        refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 3 n) ?_ ?_
        · by_cases hb:n.testBit 3=true
          · simp only [hbit3,hb,↓reduceIte]
            refine WP.spec_mono (z38 ratio2 _ ?_) ?_
            · have hle:z124 3 n≤ z124 18 443636 :=
                z63 (by norm_num) hn
              have hlt:=z42
              rw [hratio2]
              have heq:z124 3 n=z124 2 n*z145 3/2^96:=by
                rw [show z124 3 n=if n.testBit 3 then z124 2 n*z145 3/2^96 else z124 2 n from rfl,hb]
                simp
              exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
            · intro r hr
              rw [hr,hratio2]
              have heq:z124 3 n=z124 2 n*z145 3/2^96:=by
                rw [show z124 3 n=if n.testBit 3 then z124 2 n*z145 3/2^96 else z124 2 n from rfl,hb]
                simp
              exact heq.symm
          · have hb':n.testBit 3=false:=by
              cases h:n.testBit 3 with
             | false =>rfl
             | true =>exact absurd h hb
            simp only [hbit3,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
            rw [hratio2]
            simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
        · intro ratio3 hratio3
          have s14:=@z93
          have s13:=@z94
          have s11:=@z95
          have s18:=@z132
          have s19:=@z133
          have s15:=@z113
          have s17:=@z122
          have s8:=@z79
          have s16:=@z117
          have s5:=@z36
          have s2:=@z10
          have s0:=@z8
          have s1:=@z9
          have s9:=@z80
          have s7:=@z71
          have s4:=@z31
          have s3:=@z21
          have s6:=@z38
          step*
          have hbit4:(i4 != 0#i32)=n.testBit 4:=by
            have hi:i4=tick &&& 16#i32:=by
              apply IScalar.eq_of_val_eq
              exact i4_post
            rw [hi]
            exact z16 h0 (by decide)
          refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 4 n) ?_ ?_
          · by_cases hb:n.testBit 4=true
            · simp only [hbit4,hb,↓reduceIte]
              refine WP.spec_mono (z38 ratio3 _ ?_) ?_
              · have hle:z124 4 n≤ z124 18 443636 :=
                  z63 (by norm_num) hn
                have hlt:=z42
                rw [hratio3]
                have heq:z124 4 n=z124 3 n*z145 4/2^96:=by
                  rw [show z124 4 n=if n.testBit 4 then z124 3 n*z145 4/2^96 else z124 3 n from rfl,hb]
                  simp
                exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
              · intro r hr
                rw [hr,hratio3]
                have heq:z124 4 n=z124 3 n*z145 4/2^96:=by
                  rw [show z124 4 n=if n.testBit 4 then z124 3 n*z145 4/2^96 else z124 3 n from rfl,hb]
                  simp
                exact heq.symm
            · have hb':n.testBit 4=false:=by
                cases h:n.testBit 4 with
               | false =>rfl
               | true =>exact absurd h hb
              simp only [hbit4,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
              rw [hratio3]
              simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
          · intro ratio4 hratio4
            have s14:=@z93
            have s13:=@z94
            have s11:=@z95
            have s18:=@z132
            have s19:=@z133
            have s15:=@z113
            have s17:=@z122
            have s8:=@z79
            have s16:=@z117
            have s5:=@z36
            have s2:=@z10
            have s0:=@z8
            have s1:=@z9
            have s9:=@z80
            have s7:=@z71
            have s4:=@z31
            have s3:=@z21
            have s6:=@z38
            step*
            have hbit5:(i5 != 0#i32)=n.testBit 5:=by
              have hi:i5=tick &&& 32#i32:=by
                apply IScalar.eq_of_val_eq
                exact i5_post
              rw [hi]
              exact z16 h0 (by decide)
            refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 5 n) ?_ ?_
            · by_cases hb:n.testBit 5=true
              · simp only [hbit5,hb,↓reduceIte]
                refine WP.spec_mono (z38 ratio4 _ ?_) ?_
                · have hle:z124 5 n≤ z124 18 443636 :=
                    z63 (by norm_num) hn
                  have hlt:=z42
                  rw [hratio4]
                  have heq:z124 5 n=z124 4 n*z145 5/2^96:=by
                    rw [show z124 5 n=if n.testBit 5 then z124 4 n*z145 5/2^96 else z124 4 n from rfl,hb]
                    simp
                  exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                · intro r hr
                  rw [hr,hratio4]
                  have heq:z124 5 n=z124 4 n*z145 5/2^96:=by
                    rw [show z124 5 n=if n.testBit 5 then z124 4 n*z145 5/2^96 else z124 4 n from rfl,hb]
                    simp
                  exact heq.symm
              · have hb':n.testBit 5=false:=by
                  cases h:n.testBit 5 with
                 | false =>rfl
                 | true =>exact absurd h hb
                simp only [hbit5,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                rw [hratio4]
                simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
            · intro ratio5 hratio5
              have s14:=@z93
              have s13:=@z94
              have s11:=@z95
              have s18:=@z132
              have s19:=@z133
              have s15:=@z113
              have s17:=@z122
              have s8:=@z79
              have s16:=@z117
              have s5:=@z36
              have s2:=@z10
              have s0:=@z8
              have s1:=@z9
              have s9:=@z80
              have s7:=@z71
              have s4:=@z31
              have s3:=@z21
              have s6:=@z38
              step*
              have hbit6:(i6 != 0#i32)=n.testBit 6:=by
                have hi:i6=tick &&& 64#i32:=by
                  apply IScalar.eq_of_val_eq
                  exact i6_post
                rw [hi]
                exact z16 h0 (by decide)
              refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 6 n) ?_ ?_
              · by_cases hb:n.testBit 6=true
                · simp only [hbit6,hb,↓reduceIte]
                  refine WP.spec_mono (z38 ratio5 _ ?_) ?_
                  · have hle:z124 6 n≤ z124 18 443636 :=
                      z63 (by norm_num) hn
                    have hlt:=z42
                    rw [hratio5]
                    have heq:z124 6 n=z124 5 n*z145 6/2^96:=by
                      rw [show z124 6 n=if n.testBit 6 then z124 5 n*z145 6/2^96 else z124 5 n from rfl,hb]
                      simp
                    exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                  · intro r hr
                    rw [hr,hratio5]
                    have heq:z124 6 n=z124 5 n*z145 6/2^96:=by
                      rw [show z124 6 n=if n.testBit 6 then z124 5 n*z145 6/2^96 else z124 5 n from rfl,hb]
                      simp
                    exact heq.symm
                · have hb':n.testBit 6=false:=by
                    cases h:n.testBit 6 with
                   | false =>rfl
                   | true =>exact absurd h hb
                  simp only [hbit6,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                  rw [hratio5]
                  simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
              · intro ratio6 hratio6
                have s14:=@z93
                have s13:=@z94
                have s11:=@z95
                have s18:=@z132
                have s19:=@z133
                have s15:=@z113
                have s17:=@z122
                have s8:=@z79
                have s16:=@z117
                have s5:=@z36
                have s2:=@z10
                have s0:=@z8
                have s1:=@z9
                have s9:=@z80
                have s7:=@z71
                have s4:=@z31
                have s3:=@z21
                have s6:=@z38
                step*
                have hbit7:(i7 != 0#i32)=n.testBit 7:=by
                  have hi:i7=tick &&& 128#i32:=by
                    apply IScalar.eq_of_val_eq
                    exact i7_post
                  rw [hi]
                  exact z16 h0 (by decide)
                refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 7 n) ?_ ?_
                · by_cases hb:n.testBit 7=true
                  · simp only [hbit7,hb,↓reduceIte]
                    refine WP.spec_mono (z38 ratio6 _ ?_) ?_
                    · have hle:z124 7 n≤ z124 18 443636 :=
                        z63 (by norm_num) hn
                      have hlt:=z42
                      rw [hratio6]
                      have heq:z124 7 n=z124 6 n*z145 7/2^96:=by
                        rw [show z124 7 n=if n.testBit 7 then z124 6 n*z145 7/2^96 else z124 6 n from rfl,hb]
                        simp
                      exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                    · intro r hr
                      rw [hr,hratio6]
                      have heq:z124 7 n=z124 6 n*z145 7/2^96:=by
                        rw [show z124 7 n=if n.testBit 7 then z124 6 n*z145 7/2^96 else z124 6 n from rfl,hb]
                        simp
                      exact heq.symm
                  · have hb':n.testBit 7=false:=by
                      cases h:n.testBit 7 with
                     | false =>rfl
                     | true =>exact absurd h hb
                    simp only [hbit7,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                    rw [hratio6]
                    simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                · intro ratio7 hratio7
                  have s14:=@z93
                  have s13:=@z94
                  have s11:=@z95
                  have s18:=@z132
                  have s19:=@z133
                  have s15:=@z113
                  have s17:=@z122
                  have s8:=@z79
                  have s16:=@z117
                  have s5:=@z36
                  have s2:=@z10
                  have s0:=@z8
                  have s1:=@z9
                  have s9:=@z80
                  have s7:=@z71
                  have s4:=@z31
                  have s3:=@z21
                  have s6:=@z38
                  step*
                  have hbit8:(i8 != 0#i32)=n.testBit 8:=by
                    have hi:i8=tick &&& 256#i32:=by
                      apply IScalar.eq_of_val_eq
                      exact i8_post
                    rw [hi]
                    exact z16 h0 (by decide)
                  refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 8 n) ?_ ?_
                  · by_cases hb:n.testBit 8=true
                    · simp only [hbit8,hb,↓reduceIte]
                      refine WP.spec_mono (z38 ratio7 _ ?_) ?_
                      · have hle:z124 8 n≤ z124 18 443636 :=
                          z63 (by norm_num) hn
                        have hlt:=z42
                        rw [hratio7]
                        have heq:z124 8 n=z124 7 n*z145 8/2^96:=by
                          rw [show z124 8 n=if n.testBit 8 then z124 7 n*z145 8/2^96 else z124 7 n from rfl,hb]
                          simp
                        exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                      · intro r hr
                        rw [hr,hratio7]
                        have heq:z124 8 n=z124 7 n*z145 8/2^96:=by
                          rw [show z124 8 n=if n.testBit 8 then z124 7 n*z145 8/2^96 else z124 7 n from rfl,hb]
                          simp
                        exact heq.symm
                    · have hb':n.testBit 8=false:=by
                        cases h:n.testBit 8 with
                       | false =>rfl
                       | true =>exact absurd h hb
                      simp only [hbit8,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                      rw [hratio7]
                      simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                  · intro ratio8 hratio8
                    have s14:=@z93
                    have s13:=@z94
                    have s11:=@z95
                    have s18:=@z132
                    have s19:=@z133
                    have s15:=@z113
                    have s17:=@z122
                    have s8:=@z79
                    have s16:=@z117
                    have s5:=@z36
                    have s2:=@z10
                    have s0:=@z8
                    have s1:=@z9
                    have s9:=@z80
                    have s7:=@z71
                    have s4:=@z31
                    have s3:=@z21
                    have s6:=@z38
                    step*
                    have hbit9:(i9 != 0#i32)=n.testBit 9:=by
                      have hi:i9=tick &&& 512#i32:=by
                        apply IScalar.eq_of_val_eq
                        exact i9_post
                      rw [hi]
                      exact z16 h0 (by decide)
                    refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 9 n) ?_ ?_
                    · by_cases hb:n.testBit 9=true
                      · simp only [hbit9,hb,↓reduceIte]
                        refine WP.spec_mono (z38 ratio8 _ ?_) ?_
                        · have hle:z124 9 n≤ z124 18 443636 :=
                            z63 (by norm_num) hn
                          have hlt:=z42
                          rw [hratio8]
                          have heq:z124 9 n=z124 8 n*z145 9/2^96:=by
                            rw [show z124 9 n=if n.testBit 9 then z124 8 n*z145 9/2^96 else z124 8 n from rfl,hb]
                            simp
                          exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                        · intro r hr
                          rw [hr,hratio8]
                          have heq:z124 9 n=z124 8 n*z145 9/2^96:=by
                            rw [show z124 9 n=if n.testBit 9 then z124 8 n*z145 9/2^96 else z124 8 n from rfl,hb]
                            simp
                          exact heq.symm
                      · have hb':n.testBit 9=false:=by
                          cases h:n.testBit 9 with
                         | false =>rfl
                         | true =>exact absurd h hb
                        simp only [hbit9,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                        rw [hratio8]
                        simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                    · intro ratio9 hratio9
                      have s14:=@z93
                      have s13:=@z94
                      have s11:=@z95
                      have s18:=@z132
                      have s19:=@z133
                      have s15:=@z113
                      have s17:=@z122
                      have s8:=@z79
                      have s16:=@z117
                      have s5:=@z36
                      have s2:=@z10
                      have s0:=@z8
                      have s1:=@z9
                      have s9:=@z80
                      have s7:=@z71
                      have s4:=@z31
                      have s3:=@z21
                      have s6:=@z38
                      step*
                      have hbit10:(i10 != 0#i32)=n.testBit 10:=by
                        have hi:i10=tick &&& 1024#i32:=by
                          apply IScalar.eq_of_val_eq
                          exact i10_post
                        rw [hi]
                        exact z16 h0 (by decide)
                      refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 10 n) ?_ ?_
                      · by_cases hb:n.testBit 10=true
                        · simp only [hbit10,hb,↓reduceIte]
                          refine WP.spec_mono (z38 ratio9 _ ?_) ?_
                          · have hle:z124 10 n≤ z124 18 443636 :=
                              z63 (by norm_num) hn
                            have hlt:=z42
                            rw [hratio9]
                            have heq:z124 10 n=z124 9 n*z145 10/2^96:=by
                              rw [show z124 10 n=if n.testBit 10 then z124 9 n*z145 10/2^96 else z124 9 n from rfl,hb]
                              simp
                            exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                          · intro r hr
                            rw [hr,hratio9]
                            have heq:z124 10 n=z124 9 n*z145 10/2^96:=by
                              rw [show z124 10 n=if n.testBit 10 then z124 9 n*z145 10/2^96 else z124 9 n from rfl,hb]
                              simp
                            exact heq.symm
                        · have hb':n.testBit 10=false:=by
                            cases h:n.testBit 10 with
                           | false =>rfl
                           | true =>exact absurd h hb
                          simp only [hbit10,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                          rw [hratio9]
                          simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                      · intro ratio10 hratio10
                        have s14:=@z93
                        have s13:=@z94
                        have s11:=@z95
                        have s18:=@z132
                        have s19:=@z133
                        have s15:=@z113
                        have s17:=@z122
                        have s8:=@z79
                        have s16:=@z117
                        have s5:=@z36
                        have s2:=@z10
                        have s0:=@z8
                        have s1:=@z9
                        have s9:=@z80
                        have s7:=@z71
                        have s4:=@z31
                        have s3:=@z21
                        have s6:=@z38
                        step*
                        have hbit11:(i11 != 0#i32)=n.testBit 11:=by
                          have hi:i11=tick &&& 2048#i32:=by
                            apply IScalar.eq_of_val_eq
                            exact i11_post
                          rw [hi]
                          exact z16 h0 (by decide)
                        refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 11 n) ?_ ?_
                        · by_cases hb:n.testBit 11=true
                          · simp only [hbit11,hb,↓reduceIte]
                            refine WP.spec_mono (z38 ratio10 _ ?_) ?_
                            · have hle:z124 11 n≤ z124 18 443636 :=
                                z63 (by norm_num) hn
                              have hlt:=z42
                              rw [hratio10]
                              have heq:z124 11 n=z124 10 n*z145 11/2^96:=by
                                rw [show z124 11 n=if n.testBit 11 then z124 10 n*z145 11/2^96 else z124 10 n from rfl,hb]
                                simp
                              exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                            · intro r hr
                              rw [hr,hratio10]
                              have heq:z124 11 n=z124 10 n*z145 11/2^96:=by
                                rw [show z124 11 n=if n.testBit 11 then z124 10 n*z145 11/2^96 else z124 10 n from rfl,hb]
                                simp
                              exact heq.symm
                          · have hb':n.testBit 11=false:=by
                              cases h:n.testBit 11 with
                             | false =>rfl
                             | true =>exact absurd h hb
                            simp only [hbit11,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                            rw [hratio10]
                            simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                        · intro ratio11 hratio11
                          have s14:=@z93
                          have s13:=@z94
                          have s11:=@z95
                          have s18:=@z132
                          have s19:=@z133
                          have s15:=@z113
                          have s17:=@z122
                          have s8:=@z79
                          have s16:=@z117
                          have s5:=@z36
                          have s2:=@z10
                          have s0:=@z8
                          have s1:=@z9
                          have s9:=@z80
                          have s7:=@z71
                          have s4:=@z31
                          have s3:=@z21
                          have s6:=@z38
                          step*
                          have hbit12:(i12 != 0#i32)=n.testBit 12:=by
                            have hi:i12=tick &&& 4096#i32:=by
                              apply IScalar.eq_of_val_eq
                              exact i12_post
                            rw [hi]
                            exact z16 h0 (by decide)
                          refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 12 n) ?_ ?_
                          · by_cases hb:n.testBit 12=true
                            · simp only [hbit12,hb,↓reduceIte]
                              refine WP.spec_mono (z38 ratio11 _ ?_) ?_
                              · have hle:z124 12 n≤ z124 18 443636 :=
                                  z63 (by norm_num) hn
                                have hlt:=z42
                                rw [hratio11]
                                have heq:z124 12 n=z124 11 n*z145 12/2^96:=by
                                  rw [show z124 12 n=if n.testBit 12 then z124 11 n*z145 12/2^96 else z124 11 n from rfl,hb]
                                  simp
                                exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                              · intro r hr
                                rw [hr,hratio11]
                                have heq:z124 12 n=z124 11 n*z145 12/2^96:=by
                                  rw [show z124 12 n=if n.testBit 12 then z124 11 n*z145 12/2^96 else z124 11 n from rfl,hb]
                                  simp
                                exact heq.symm
                            · have hb':n.testBit 12=false:=by
                                cases h:n.testBit 12 with
                               | false =>rfl
                               | true =>exact absurd h hb
                              simp only [hbit12,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                              rw [hratio11]
                              simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                          · intro ratio12 hratio12
                            have s14:=@z93
                            have s13:=@z94
                            have s11:=@z95
                            have s18:=@z132
                            have s19:=@z133
                            have s15:=@z113
                            have s17:=@z122
                            have s8:=@z79
                            have s16:=@z117
                            have s5:=@z36
                            have s2:=@z10
                            have s0:=@z8
                            have s1:=@z9
                            have s9:=@z80
                            have s7:=@z71
                            have s4:=@z31
                            have s3:=@z21
                            have s6:=@z38
                            step*
                            have hbit13:(i13 != 0#i32)=n.testBit 13:=by
                              have hi:i13=tick &&& 8192#i32:=by
                                apply IScalar.eq_of_val_eq
                                exact i13_post
                              rw [hi]
                              exact z16 h0 (by decide)
                            refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 13 n) ?_ ?_
                            · by_cases hb:n.testBit 13=true
                              · simp only [hbit13,hb,↓reduceIte]
                                refine WP.spec_mono (z38 ratio12 _ ?_) ?_
                                · have hle:z124 13 n≤ z124 18 443636 :=
                                    z63 (by norm_num) hn
                                  have hlt:=z42
                                  rw [hratio12]
                                  have heq:z124 13 n=z124 12 n*z145 13/2^96:=by
                                    rw [show z124 13 n=if n.testBit 13 then z124 12 n*z145 13/2^96 else z124 12 n from rfl,hb]
                                    simp
                                  exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                · intro r hr
                                  rw [hr,hratio12]
                                  have heq:z124 13 n=z124 12 n*z145 13/2^96:=by
                                    rw [show z124 13 n=if n.testBit 13 then z124 12 n*z145 13/2^96 else z124 12 n from rfl,hb]
                                    simp
                                  exact heq.symm
                              · have hb':n.testBit 13=false:=by
                                  cases h:n.testBit 13 with
                                 | false =>rfl
                                 | true =>exact absurd h hb
                                simp only [hbit13,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                rw [hratio12]
                                simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                            · intro ratio13 hratio13
                              have s14:=@z93
                              have s13:=@z94
                              have s11:=@z95
                              have s18:=@z132
                              have s19:=@z133
                              have s15:=@z113
                              have s17:=@z122
                              have s8:=@z79
                              have s16:=@z117
                              have s5:=@z36
                              have s2:=@z10
                              have s0:=@z8
                              have s1:=@z9
                              have s9:=@z80
                              have s7:=@z71
                              have s4:=@z31
                              have s3:=@z21
                              have s6:=@z38
                              step*
                              have hbit14:(i14 != 0#i32)=n.testBit 14:=by
                                have hi:i14=tick &&& 16384#i32:=by
                                  apply IScalar.eq_of_val_eq
                                  exact i14_post
                                rw [hi]
                                exact z16 h0 (by decide)
                              refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 14 n) ?_ ?_
                              · by_cases hb:n.testBit 14=true
                                · simp only [hbit14,hb,↓reduceIte]
                                  refine WP.spec_mono (z38 ratio13 _ ?_) ?_
                                  · have hle:z124 14 n≤ z124 18 443636 :=
                                      z63 (by norm_num) hn
                                    have hlt:=z42
                                    rw [hratio13]
                                    have heq:z124 14 n=z124 13 n*z145 14/2^96:=by
                                      rw [show z124 14 n=if n.testBit 14 then z124 13 n*z145 14/2^96 else z124 13 n from rfl,hb]
                                      simp
                                    exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                  · intro r hr
                                    rw [hr,hratio13]
                                    have heq:z124 14 n=z124 13 n*z145 14/2^96:=by
                                      rw [show z124 14 n=if n.testBit 14 then z124 13 n*z145 14/2^96 else z124 13 n from rfl,hb]
                                      simp
                                    exact heq.symm
                                · have hb':n.testBit 14=false:=by
                                    cases h:n.testBit 14 with
                                   | false =>rfl
                                   | true =>exact absurd h hb
                                  simp only [hbit14,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                  rw [hratio13]
                                  simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                              · intro ratio14 hratio14
                                have s14:=@z93
                                have s13:=@z94
                                have s11:=@z95
                                have s18:=@z132
                                have s19:=@z133
                                have s15:=@z113
                                have s17:=@z122
                                have s8:=@z79
                                have s16:=@z117
                                have s5:=@z36
                                have s2:=@z10
                                have s0:=@z8
                                have s1:=@z9
                                have s9:=@z80
                                have s7:=@z71
                                have s4:=@z31
                                have s3:=@z21
                                have s6:=@z38
                                step*
                                have hbit15:(i15 != 0#i32)=n.testBit 15:=by
                                  have hi:i15=tick &&& 32768#i32:=by
                                    apply IScalar.eq_of_val_eq
                                    exact i15_post
                                  rw [hi]
                                  exact z16 h0 (by decide)
                                refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 15 n) ?_ ?_
                                · by_cases hb:n.testBit 15=true
                                  · simp only [hbit15,hb,↓reduceIte]
                                    refine WP.spec_mono (z38 ratio14 _ ?_) ?_
                                    · have hle:z124 15 n≤ z124 18 443636 :=
                                        z63 (by norm_num) hn
                                      have hlt:=z42
                                      rw [hratio14]
                                      have heq:z124 15 n=z124 14 n*z145 15/2^96:=by
                                        rw [show z124 15 n=if n.testBit 15 then z124 14 n*z145 15/2^96 else z124 14 n from rfl,hb]
                                        simp
                                      exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                    · intro r hr
                                      rw [hr,hratio14]
                                      have heq:z124 15 n=z124 14 n*z145 15/2^96:=by
                                        rw [show z124 15 n=if n.testBit 15 then z124 14 n*z145 15/2^96 else z124 14 n from rfl,hb]
                                        simp
                                      exact heq.symm
                                  · have hb':n.testBit 15=false:=by
                                      cases h:n.testBit 15 with
                                     | false =>rfl
                                     | true =>exact absurd h hb
                                    simp only [hbit15,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                    rw [hratio14]
                                    simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                                · intro ratio15 hratio15
                                  have s14:=@z93
                                  have s13:=@z94
                                  have s11:=@z95
                                  have s18:=@z132
                                  have s19:=@z133
                                  have s15:=@z113
                                  have s17:=@z122
                                  have s8:=@z79
                                  have s16:=@z117
                                  have s5:=@z36
                                  have s2:=@z10
                                  have s0:=@z8
                                  have s1:=@z9
                                  have s9:=@z80
                                  have s7:=@z71
                                  have s4:=@z31
                                  have s3:=@z21
                                  have s6:=@z38
                                  step*
                                  have hbit16:(i16 != 0#i32)=n.testBit 16:=by
                                    have hi:i16=tick &&& 65536#i32:=by
                                      apply IScalar.eq_of_val_eq
                                      exact i16_post
                                    rw [hi]
                                    exact z16 h0 (by decide)
                                  refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 16 n) ?_ ?_
                                  · by_cases hb:n.testBit 16=true
                                    · simp only [hbit16,hb,↓reduceIte]
                                      refine WP.spec_mono (z38 ratio15 _ ?_) ?_
                                      · have hle:z124 16 n≤ z124 18 443636 :=
                                          z63 (by norm_num) hn
                                        have hlt:=z42
                                        rw [hratio15]
                                        have heq:z124 16 n=z124 15 n*z145 16/2^96:=by
                                          rw [show z124 16 n=if n.testBit 16 then z124 15 n*z145 16/2^96 else z124 15 n from rfl,hb]
                                          simp
                                        exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                      · intro r hr
                                        rw [hr,hratio15]
                                        have heq:z124 16 n=z124 15 n*z145 16/2^96:=by
                                          rw [show z124 16 n=if n.testBit 16 then z124 15 n*z145 16/2^96 else z124 15 n from rfl,hb]
                                          simp
                                        exact heq.symm
                                    · have hb':n.testBit 16=false:=by
                                        cases h:n.testBit 16 with
                                       | false =>rfl
                                       | true =>exact absurd h hb
                                      simp only [hbit16,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                      rw [hratio15]
                                      simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                                  · intro ratio16 hratio16
                                    have s14:=@z93
                                    have s13:=@z94
                                    have s11:=@z95
                                    have s18:=@z132
                                    have s19:=@z133
                                    have s15:=@z113
                                    have s17:=@z122
                                    have s8:=@z79
                                    have s16:=@z117
                                    have s5:=@z36
                                    have s2:=@z10
                                    have s0:=@z8
                                    have s1:=@z9
                                    have s9:=@z80
                                    have s7:=@z71
                                    have s4:=@z31
                                    have s3:=@z21
                                    have s6:=@z38
                                    step*
                                    have hbit17:(i17 != 0#i32)=n.testBit 17:=by
                                      have hi:i17=tick &&& 131072#i32:=by
                                        apply IScalar.eq_of_val_eq
                                        exact i17_post
                                      rw [hi]
                                      exact z16 h0 (by decide)
                                    refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 17 n) ?_ ?_
                                    · by_cases hb:n.testBit 17=true
                                      · simp only [hbit17,hb,↓reduceIte]
                                        refine WP.spec_mono (z38 ratio16 _ ?_) ?_
                                        · have hle:z124 17 n≤ z124 18 443636 :=
                                            z63 (by norm_num) hn
                                          have hlt:=z42
                                          rw [hratio16]
                                          have heq:z124 17 n=z124 16 n*z145 17/2^96:=by
                                            rw [show z124 17 n=if n.testBit 17 then z124 16 n*z145 17/2^96 else z124 16 n from rfl,hb]
                                            simp
                                          exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                        · intro r hr
                                          rw [hr,hratio16]
                                          have heq:z124 17 n=z124 16 n*z145 17/2^96:=by
                                            rw [show z124 17 n=if n.testBit 17 then z124 16 n*z145 17/2^96 else z124 16 n from rfl,hb]
                                            simp
                                          exact heq.symm
                                      · have hb':n.testBit 17=false:=by
                                          cases h:n.testBit 17 with
                                         | false =>rfl
                                         | true =>exact absurd h hb
                                        simp only [hbit17,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                        rw [hratio16]
                                        simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                                    · intro ratio17 hratio17
                                      have s14:=@z93
                                      have s13:=@z94
                                      have s11:=@z95
                                      have s18:=@z132
                                      have s19:=@z133
                                      have s15:=@z113
                                      have s17:=@z122
                                      have s8:=@z79
                                      have s16:=@z117
                                      have s5:=@z36
                                      have s2:=@z10
                                      have s0:=@z8
                                      have s1:=@z9
                                      have s9:=@z80
                                      have s7:=@z71
                                      have s4:=@z31
                                      have s3:=@z21
                                      have s6:=@z38
                                      step*
                                      have hbit18:(i18 != 0#i32)=n.testBit 18:=by
                                        have hi:i18=tick &&& 262144#i32:=by
                                          apply IScalar.eq_of_val_eq
                                          exact i18_post
                                        rw [hi]
                                        exact z16 h0 (by decide)
                                      refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z124 18 n) ?_ ?_
                                      · by_cases hb:n.testBit 18=true
                                        · simp only [hbit18,hb,↓reduceIte]
                                          refine WP.spec_mono (z38 ratio17 _ ?_) ?_
                                          · have hle:z124 18 n≤ z124 18 443636 :=
                                              z63 (by norm_num) hn
                                            have hlt:=z42
                                            rw [hratio17]
                                            have heq:z124 18 n=z124 17 n*z145 18/2^96:=by
                                              rw [show z124 18 n=if n.testBit 18 then z124 17 n*z145 18/2^96 else z124 17 n from rfl,hb]
                                              simp
                                            exact lt_of_le_of_lt (heq.symm ▸ hle) hlt
                                          · intro r hr
                                            rw [hr,hratio17]
                                            have heq:z124 18 n=z124 17 n*z145 18/2^96:=by
                                              rw [show z124 18 n=if n.testBit 18 then z124 17 n*z145 18/2^96 else z124 17 n from rfl,hb]
                                              simp
                                            exact heq.symm
                                        · have hb':n.testBit 18=false:=by
                                            cases h:n.testBit 18 with
                                           | false =>rfl
                                           | true =>exact absurd h hb
                                          simp only [hbit18,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                          rw [hratio17]
                                          simp only [z124,hb',Bool.false_eq_true,↓reduceIte]
                                      · intro ratio18 hratio18
                                        have s14:=@z93
                                        have s13:=@z94
                                        have s11:=@z95
                                        have s18:=@z132
                                        have s19:=@z133
                                        have s15:=@z113
                                        have s17:=@z122
                                        have s8:=@z79
                                        have s16:=@z117
                                        have s5:=@z36
                                        have s2:=@z10
                                        have s0:=@z8
                                        have s1:=@z9
                                        have s9:=@z80
                                        have s7:=@z71
                                        have s4:=@z31
                                        have s3:=@z21
                                        have s6:=@z38
                                        step*
                                        simp_all [z126,Nat.shiftRight_eq_div_pow]
theorem z100 {tick:I32}
    (hlo : -443636≤ tick.val) (hneg:tick.val< 0) :
    core.num.I32.abs tick⦃x=>x.val=-tick.val⦄:=by
  have hnat:(tick.val.natAbs:Int)=-tick.val:=by omega
  have hb:IScalar.check_bounds .I32 (tick.val.natAbs:Int):=by
    simp only [IScalar.check_bounds,hnat]
    norm_num
    omega
  unfold core.num.I32.abs IScalar.tryMk IScalar.tryMkOpt
  rw [dif_pos hb]
  simp [hnat]
theorem z139 {k:Nat} (hk:1≤ k) (hk18:k≤ 18):z146 k< 2^64:=by
  rcases (by omega:k=1∨k=2∨k=3∨k=4∨k=5∨k=6 ∨
    k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 ∨
    k=15∨k=16∨k=17∨k=18) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl<;>decide
theorem z28 {ratio c:U128} {k a:Nat}
    (hk:1≤ k) (hk18:k≤ 18) (hb:a.testBit k=true)
    (hr:ratio.val=z125 (k-1) a) (hc:c.val=z146 k) :
    (do let x ← ratio*c;x >>> 64#i32)⦃r=>r.val=z125 k a⦄:=by
  have hbound:ratio.val*c.val< 2^128:=by
    rw [hr,hc]
    have hle:z125 (k-1) a≤ 2^64:=z108 (by omega)
    have hclt:z146 k< 2^64:=z139 hk hk18
    nlinarith [hle,hclt]
  obtain ⟨k',rfl⟩:∃ k',k=k'+1:=⟨k-1,by omega⟩
  simp only [Nat.add_sub_cancel] at hr
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  have s4:=@z31
  have s3:=@z21
  have s6:=@z38
  have s12:=@z100
  step*<;>simp_all [z125,hb,Nat.shiftRight_eq_div_pow]
set_option maxHeartbeats 10000000 in
theorem z1 {tick:I32}
    (hlo : -443636≤ tick.val) (hneg:tick.val< 0) :
    tick_math.get_sqrt_price_negative_tick tick
     ⦃p=>p.val=z127 (-tick.val).toNat⦄:=by
  set a:=(-tick.val).toNat with ha_def
  have ha:a≤ 443636:=by omega
  unfold tick_math.get_sqrt_price_negative_tick
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  have s4:=@z31
  have s3:=@z21
  have s6:=@z38
  have s12:=@z100
  step*
  have s14:=@z93
  have s13:=@z94
  have s11:=@z95
  have s18:=@z132
  have s19:=@z133
  have s15:=@z113
  have s17:=@z122
  have s8:=@z79
  have s16:=@z117
  have s5:=@z36
  have s2:=@z10
  have s0:=@z8
  have s1:=@z9
  have s9:=@z80
  have s7:=@z71
  have s4:=@z31
  have s3:=@z21
  have s6:=@z38
  have s12:=@z100
  step*
  have hbit0:(i != 0#i32)=a.testBit 0:=by
    have hi:i=abs_tick &&& 1#i32:=by
      apply IScalar.eq_of_val_eq
      exact i_post
    rw [hi]
    have h:=z16 (tick:=abs_tick) (mask:=1#i32) (k:=0) (by omega) (by decide)
    rwa [abs_tick_post] at h
  refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 0 a) ?_ ?_
  · by_cases hb:a.testBit 0=true
    · simp only [hbit0,hb,↓reduceIte,WP.spec_ok]
      simp only [z125,hb,↓reduceIte]
      rfl
    · have hb':a.testBit 0=false:=by
        cases h:a.testBit 0 with
       | false =>rfl
       | true =>exact absurd h hb
      simp only [hbit0,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
      simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
      rfl
  · intro ratio hratio
    have s14:=@z93
    have s13:=@z94
    have s11:=@z95
    have s18:=@z132
    have s19:=@z133
    have s15:=@z113
    have s17:=@z122
    have s8:=@z79
    have s16:=@z117
    have s5:=@z36
    have s2:=@z10
    have s0:=@z8
    have s1:=@z9
    have s9:=@z80
    have s7:=@z71
    have s4:=@z31
    have s3:=@z21
    have s6:=@z38
    have s12:=@z100
    step*
    have hbit1:(i1 != 0#i32)=a.testBit 1:=by
      have hi:i1=abs_tick &&& 2#i32:=by
        apply IScalar.eq_of_val_eq
        exact i1_post
      rw [hi]
      have h:=z16 (tick:=abs_tick) (mask:=2#i32) (k:=1) (by omega) (by decide)
      rwa [abs_tick_post] at h
    refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 1 a) ?_ ?_
    · by_cases hb:a.testBit 1=true
      · simp only [hbit1,hb,↓reduceIte]
        exact z28 (by norm_num) (by norm_num) hb hratio rfl
      · have hb':a.testBit 1=false:=by
          cases h:a.testBit 1 with
         | false =>rfl
         | true =>exact absurd h hb
        simp only [hbit1,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
        rw [hratio]
        simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
    · intro ratio1 hratio1
      have s14:=@z93
      have s13:=@z94
      have s11:=@z95
      have s18:=@z132
      have s19:=@z133
      have s15:=@z113
      have s17:=@z122
      have s8:=@z79
      have s16:=@z117
      have s5:=@z36
      have s2:=@z10
      have s0:=@z8
      have s1:=@z9
      have s9:=@z80
      have s7:=@z71
      have s4:=@z31
      have s3:=@z21
      have s6:=@z38
      have s12:=@z100
      step*
      have hbit2:(i2 != 0#i32)=a.testBit 2:=by
        have hi:i2=abs_tick &&& 4#i32:=by
          apply IScalar.eq_of_val_eq
          exact i2_post
        rw [hi]
        have h:=z16 (tick:=abs_tick) (mask:=4#i32) (k:=2) (by omega) (by decide)
        rwa [abs_tick_post] at h
      refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 2 a) ?_ ?_
      · by_cases hb:a.testBit 2=true
        · simp only [hbit2,hb,↓reduceIte]
          exact z28 (by norm_num) (by norm_num) hb hratio1 rfl
        · have hb':a.testBit 2=false:=by
            cases h:a.testBit 2 with
           | false =>rfl
           | true =>exact absurd h hb
          simp only [hbit2,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
          rw [hratio1]
          simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
      · intro ratio2 hratio2
        have s14:=@z93
        have s13:=@z94
        have s11:=@z95
        have s18:=@z132
        have s19:=@z133
        have s15:=@z113
        have s17:=@z122
        have s8:=@z79
        have s16:=@z117
        have s5:=@z36
        have s2:=@z10
        have s0:=@z8
        have s1:=@z9
        have s9:=@z80
        have s7:=@z71
        have s4:=@z31
        have s3:=@z21
        have s6:=@z38
        have s12:=@z100
        step*
        have hbit3:(i3 != 0#i32)=a.testBit 3:=by
          have hi:i3=abs_tick &&& 8#i32:=by
            apply IScalar.eq_of_val_eq
            exact i3_post
          rw [hi]
          have h:=z16 (tick:=abs_tick) (mask:=8#i32) (k:=3) (by omega) (by decide)
          rwa [abs_tick_post] at h
        refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 3 a) ?_ ?_
        · by_cases hb:a.testBit 3=true
          · simp only [hbit3,hb,↓reduceIte]
            exact z28 (by norm_num) (by norm_num) hb hratio2 rfl
          · have hb':a.testBit 3=false:=by
              cases h:a.testBit 3 with
             | false =>rfl
             | true =>exact absurd h hb
            simp only [hbit3,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
            rw [hratio2]
            simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
        · intro ratio3 hratio3
          have s14:=@z93
          have s13:=@z94
          have s11:=@z95
          have s18:=@z132
          have s19:=@z133
          have s15:=@z113
          have s17:=@z122
          have s8:=@z79
          have s16:=@z117
          have s5:=@z36
          have s2:=@z10
          have s0:=@z8
          have s1:=@z9
          have s9:=@z80
          have s7:=@z71
          have s4:=@z31
          have s3:=@z21
          have s6:=@z38
          have s12:=@z100
          step*
          have hbit4:(i4 != 0#i32)=a.testBit 4:=by
            have hi:i4=abs_tick &&& 16#i32:=by
              apply IScalar.eq_of_val_eq
              exact i4_post
            rw [hi]
            have h:=z16 (tick:=abs_tick) (mask:=16#i32) (k:=4) (by omega) (by decide)
            rwa [abs_tick_post] at h
          refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 4 a) ?_ ?_
          · by_cases hb:a.testBit 4=true
            · simp only [hbit4,hb,↓reduceIte]
              exact z28 (by norm_num) (by norm_num) hb hratio3 rfl
            · have hb':a.testBit 4=false:=by
                cases h:a.testBit 4 with
               | false =>rfl
               | true =>exact absurd h hb
              simp only [hbit4,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
              rw [hratio3]
              simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
          · intro ratio4 hratio4
            have s14:=@z93
            have s13:=@z94
            have s11:=@z95
            have s18:=@z132
            have s19:=@z133
            have s15:=@z113
            have s17:=@z122
            have s8:=@z79
            have s16:=@z117
            have s5:=@z36
            have s2:=@z10
            have s0:=@z8
            have s1:=@z9
            have s9:=@z80
            have s7:=@z71
            have s4:=@z31
            have s3:=@z21
            have s6:=@z38
            have s12:=@z100
            step*
            have hbit5:(i5 != 0#i32)=a.testBit 5:=by
              have hi:i5=abs_tick &&& 32#i32:=by
                apply IScalar.eq_of_val_eq
                exact i5_post
              rw [hi]
              have h:=z16 (tick:=abs_tick) (mask:=32#i32) (k:=5) (by omega) (by decide)
              rwa [abs_tick_post] at h
            refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 5 a) ?_ ?_
            · by_cases hb:a.testBit 5=true
              · simp only [hbit5,hb,↓reduceIte]
                exact z28 (by norm_num) (by norm_num) hb hratio4 rfl
              · have hb':a.testBit 5=false:=by
                  cases h:a.testBit 5 with
                 | false =>rfl
                 | true =>exact absurd h hb
                simp only [hbit5,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                rw [hratio4]
                simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
            · intro ratio5 hratio5
              have s14:=@z93
              have s13:=@z94
              have s11:=@z95
              have s18:=@z132
              have s19:=@z133
              have s15:=@z113
              have s17:=@z122
              have s8:=@z79
              have s16:=@z117
              have s5:=@z36
              have s2:=@z10
              have s0:=@z8
              have s1:=@z9
              have s9:=@z80
              have s7:=@z71
              have s4:=@z31
              have s3:=@z21
              have s6:=@z38
              have s12:=@z100
              step*
              have hbit6:(i6 != 0#i32)=a.testBit 6:=by
                have hi:i6=abs_tick &&& 64#i32:=by
                  apply IScalar.eq_of_val_eq
                  exact i6_post
                rw [hi]
                have h:=z16 (tick:=abs_tick) (mask:=64#i32) (k:=6) (by omega) (by decide)
                rwa [abs_tick_post] at h
              refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 6 a) ?_ ?_
              · by_cases hb:a.testBit 6=true
                · simp only [hbit6,hb,↓reduceIte]
                  exact z28 (by norm_num) (by norm_num) hb hratio5 rfl
                · have hb':a.testBit 6=false:=by
                    cases h:a.testBit 6 with
                   | false =>rfl
                   | true =>exact absurd h hb
                  simp only [hbit6,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                  rw [hratio5]
                  simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
              · intro ratio6 hratio6
                have s14:=@z93
                have s13:=@z94
                have s11:=@z95
                have s18:=@z132
                have s19:=@z133
                have s15:=@z113
                have s17:=@z122
                have s8:=@z79
                have s16:=@z117
                have s5:=@z36
                have s2:=@z10
                have s0:=@z8
                have s1:=@z9
                have s9:=@z80
                have s7:=@z71
                have s4:=@z31
                have s3:=@z21
                have s6:=@z38
                have s12:=@z100
                step*
                have hbit7:(i7 != 0#i32)=a.testBit 7:=by
                  have hi:i7=abs_tick &&& 128#i32:=by
                    apply IScalar.eq_of_val_eq
                    exact i7_post
                  rw [hi]
                  have h:=z16 (tick:=abs_tick) (mask:=128#i32) (k:=7) (by omega) (by decide)
                  rwa [abs_tick_post] at h
                refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 7 a) ?_ ?_
                · by_cases hb:a.testBit 7=true
                  · simp only [hbit7,hb,↓reduceIte]
                    exact z28 (by norm_num) (by norm_num) hb hratio6 rfl
                  · have hb':a.testBit 7=false:=by
                      cases h:a.testBit 7 with
                     | false =>rfl
                     | true =>exact absurd h hb
                    simp only [hbit7,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                    rw [hratio6]
                    simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                · intro ratio7 hratio7
                  have s14:=@z93
                  have s13:=@z94
                  have s11:=@z95
                  have s18:=@z132
                  have s19:=@z133
                  have s15:=@z113
                  have s17:=@z122
                  have s8:=@z79
                  have s16:=@z117
                  have s5:=@z36
                  have s2:=@z10
                  have s0:=@z8
                  have s1:=@z9
                  have s9:=@z80
                  have s7:=@z71
                  have s4:=@z31
                  have s3:=@z21
                  have s6:=@z38
                  have s12:=@z100
                  step*
                  have hbit8:(i8 != 0#i32)=a.testBit 8:=by
                    have hi:i8=abs_tick &&& 256#i32:=by
                      apply IScalar.eq_of_val_eq
                      exact i8_post
                    rw [hi]
                    have h:=z16 (tick:=abs_tick) (mask:=256#i32) (k:=8) (by omega) (by decide)
                    rwa [abs_tick_post] at h
                  refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 8 a) ?_ ?_
                  · by_cases hb:a.testBit 8=true
                    · simp only [hbit8,hb,↓reduceIte]
                      exact z28 (by norm_num) (by norm_num) hb hratio7 rfl
                    · have hb':a.testBit 8=false:=by
                        cases h:a.testBit 8 with
                       | false =>rfl
                       | true =>exact absurd h hb
                      simp only [hbit8,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                      rw [hratio7]
                      simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                  · intro ratio8 hratio8
                    have s14:=@z93
                    have s13:=@z94
                    have s11:=@z95
                    have s18:=@z132
                    have s19:=@z133
                    have s15:=@z113
                    have s17:=@z122
                    have s8:=@z79
                    have s16:=@z117
                    have s5:=@z36
                    have s2:=@z10
                    have s0:=@z8
                    have s1:=@z9
                    have s9:=@z80
                    have s7:=@z71
                    have s4:=@z31
                    have s3:=@z21
                    have s6:=@z38
                    have s12:=@z100
                    step*
                    have hbit9:(i9 != 0#i32)=a.testBit 9:=by
                      have hi:i9=abs_tick &&& 512#i32:=by
                        apply IScalar.eq_of_val_eq
                        exact i9_post
                      rw [hi]
                      have h:=z16 (tick:=abs_tick) (mask:=512#i32) (k:=9) (by omega) (by decide)
                      rwa [abs_tick_post] at h
                    refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 9 a) ?_ ?_
                    · by_cases hb:a.testBit 9=true
                      · simp only [hbit9,hb,↓reduceIte]
                        exact z28 (by norm_num) (by norm_num) hb hratio8 rfl
                      · have hb':a.testBit 9=false:=by
                          cases h:a.testBit 9 with
                         | false =>rfl
                         | true =>exact absurd h hb
                        simp only [hbit9,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                        rw [hratio8]
                        simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                    · intro ratio9 hratio9
                      have s14:=@z93
                      have s13:=@z94
                      have s11:=@z95
                      have s18:=@z132
                      have s19:=@z133
                      have s15:=@z113
                      have s17:=@z122
                      have s8:=@z79
                      have s16:=@z117
                      have s5:=@z36
                      have s2:=@z10
                      have s0:=@z8
                      have s1:=@z9
                      have s9:=@z80
                      have s7:=@z71
                      have s4:=@z31
                      have s3:=@z21
                      have s6:=@z38
                      have s12:=@z100
                      step*
                      have hbit10:(i10 != 0#i32)=a.testBit 10:=by
                        have hi:i10=abs_tick &&& 1024#i32:=by
                          apply IScalar.eq_of_val_eq
                          exact i10_post
                        rw [hi]
                        have h:=z16 (tick:=abs_tick) (mask:=1024#i32) (k:=10) (by omega) (by decide)
                        rwa [abs_tick_post] at h
                      refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 10 a) ?_ ?_
                      · by_cases hb:a.testBit 10=true
                        · simp only [hbit10,hb,↓reduceIte]
                          exact z28 (by norm_num) (by norm_num) hb hratio9 rfl
                        · have hb':a.testBit 10=false:=by
                            cases h:a.testBit 10 with
                           | false =>rfl
                           | true =>exact absurd h hb
                          simp only [hbit10,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                          rw [hratio9]
                          simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                      · intro ratio10 hratio10
                        have s14:=@z93
                        have s13:=@z94
                        have s11:=@z95
                        have s18:=@z132
                        have s19:=@z133
                        have s15:=@z113
                        have s17:=@z122
                        have s8:=@z79
                        have s16:=@z117
                        have s5:=@z36
                        have s2:=@z10
                        have s0:=@z8
                        have s1:=@z9
                        have s9:=@z80
                        have s7:=@z71
                        have s4:=@z31
                        have s3:=@z21
                        have s6:=@z38
                        have s12:=@z100
                        step*
                        have hbit11:(i11 != 0#i32)=a.testBit 11:=by
                          have hi:i11=abs_tick &&& 2048#i32:=by
                            apply IScalar.eq_of_val_eq
                            exact i11_post
                          rw [hi]
                          have h:=z16 (tick:=abs_tick) (mask:=2048#i32) (k:=11) (by omega) (by decide)
                          rwa [abs_tick_post] at h
                        refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 11 a) ?_ ?_
                        · by_cases hb:a.testBit 11=true
                          · simp only [hbit11,hb,↓reduceIte]
                            exact z28 (by norm_num) (by norm_num) hb hratio10 rfl
                          · have hb':a.testBit 11=false:=by
                              cases h:a.testBit 11 with
                             | false =>rfl
                             | true =>exact absurd h hb
                            simp only [hbit11,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                            rw [hratio10]
                            simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                        · intro ratio11 hratio11
                          have s14:=@z93
                          have s13:=@z94
                          have s11:=@z95
                          have s18:=@z132
                          have s19:=@z133
                          have s15:=@z113
                          have s17:=@z122
                          have s8:=@z79
                          have s16:=@z117
                          have s5:=@z36
                          have s2:=@z10
                          have s0:=@z8
                          have s1:=@z9
                          have s9:=@z80
                          have s7:=@z71
                          have s4:=@z31
                          have s3:=@z21
                          have s6:=@z38
                          have s12:=@z100
                          step*
                          have hbit12:(i12 != 0#i32)=a.testBit 12:=by
                            have hi:i12=abs_tick &&& 4096#i32:=by
                              apply IScalar.eq_of_val_eq
                              exact i12_post
                            rw [hi]
                            have h:=z16 (tick:=abs_tick) (mask:=4096#i32) (k:=12) (by omega) (by decide)
                            rwa [abs_tick_post] at h
                          refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 12 a) ?_ ?_
                          · by_cases hb:a.testBit 12=true
                            · simp only [hbit12,hb,↓reduceIte]
                              exact z28 (by norm_num) (by norm_num) hb hratio11 rfl
                            · have hb':a.testBit 12=false:=by
                                cases h:a.testBit 12 with
                               | false =>rfl
                               | true =>exact absurd h hb
                              simp only [hbit12,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                              rw [hratio11]
                              simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                          · intro ratio12 hratio12
                            have s14:=@z93
                            have s13:=@z94
                            have s11:=@z95
                            have s18:=@z132
                            have s19:=@z133
                            have s15:=@z113
                            have s17:=@z122
                            have s8:=@z79
                            have s16:=@z117
                            have s5:=@z36
                            have s2:=@z10
                            have s0:=@z8
                            have s1:=@z9
                            have s9:=@z80
                            have s7:=@z71
                            have s4:=@z31
                            have s3:=@z21
                            have s6:=@z38
                            have s12:=@z100
                            step*
                            have hbit13:(i13 != 0#i32)=a.testBit 13:=by
                              have hi:i13=abs_tick &&& 8192#i32:=by
                                apply IScalar.eq_of_val_eq
                                exact i13_post
                              rw [hi]
                              have h:=z16 (tick:=abs_tick) (mask:=8192#i32) (k:=13) (by omega) (by decide)
                              rwa [abs_tick_post] at h
                            refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 13 a) ?_ ?_
                            · by_cases hb:a.testBit 13=true
                              · simp only [hbit13,hb,↓reduceIte]
                                exact z28 (by norm_num) (by norm_num) hb hratio12 rfl
                              · have hb':a.testBit 13=false:=by
                                  cases h:a.testBit 13 with
                                 | false =>rfl
                                 | true =>exact absurd h hb
                                simp only [hbit13,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                rw [hratio12]
                                simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                            · intro ratio13 hratio13
                              have s14:=@z93
                              have s13:=@z94
                              have s11:=@z95
                              have s18:=@z132
                              have s19:=@z133
                              have s15:=@z113
                              have s17:=@z122
                              have s8:=@z79
                              have s16:=@z117
                              have s5:=@z36
                              have s2:=@z10
                              have s0:=@z8
                              have s1:=@z9
                              have s9:=@z80
                              have s7:=@z71
                              have s4:=@z31
                              have s3:=@z21
                              have s6:=@z38
                              have s12:=@z100
                              step*
                              have hbit14:(i14 != 0#i32)=a.testBit 14:=by
                                have hi:i14=abs_tick &&& 16384#i32:=by
                                  apply IScalar.eq_of_val_eq
                                  exact i14_post
                                rw [hi]
                                have h:=z16 (tick:=abs_tick) (mask:=16384#i32) (k:=14) (by omega) (by decide)
                                rwa [abs_tick_post] at h
                              refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 14 a) ?_ ?_
                              · by_cases hb:a.testBit 14=true
                                · simp only [hbit14,hb,↓reduceIte]
                                  exact z28 (by norm_num) (by norm_num) hb hratio13 rfl
                                · have hb':a.testBit 14=false:=by
                                    cases h:a.testBit 14 with
                                   | false =>rfl
                                   | true =>exact absurd h hb
                                  simp only [hbit14,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                  rw [hratio13]
                                  simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                              · intro ratio14 hratio14
                                have s14:=@z93
                                have s13:=@z94
                                have s11:=@z95
                                have s18:=@z132
                                have s19:=@z133
                                have s15:=@z113
                                have s17:=@z122
                                have s8:=@z79
                                have s16:=@z117
                                have s5:=@z36
                                have s2:=@z10
                                have s0:=@z8
                                have s1:=@z9
                                have s9:=@z80
                                have s7:=@z71
                                have s4:=@z31
                                have s3:=@z21
                                have s6:=@z38
                                have s12:=@z100
                                step*
                                have hbit15:(i15 != 0#i32)=a.testBit 15:=by
                                  have hi:i15=abs_tick &&& 32768#i32:=by
                                    apply IScalar.eq_of_val_eq
                                    exact i15_post
                                  rw [hi]
                                  have h:=z16 (tick:=abs_tick) (mask:=32768#i32) (k:=15) (by omega) (by decide)
                                  rwa [abs_tick_post] at h
                                refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 15 a) ?_ ?_
                                · by_cases hb:a.testBit 15=true
                                  · simp only [hbit15,hb,↓reduceIte]
                                    exact z28 (by norm_num) (by norm_num) hb hratio14 rfl
                                  · have hb':a.testBit 15=false:=by
                                      cases h:a.testBit 15 with
                                     | false =>rfl
                                     | true =>exact absurd h hb
                                    simp only [hbit15,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                    rw [hratio14]
                                    simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                                · intro ratio15 hratio15
                                  have s14:=@z93
                                  have s13:=@z94
                                  have s11:=@z95
                                  have s18:=@z132
                                  have s19:=@z133
                                  have s15:=@z113
                                  have s17:=@z122
                                  have s8:=@z79
                                  have s16:=@z117
                                  have s5:=@z36
                                  have s2:=@z10
                                  have s0:=@z8
                                  have s1:=@z9
                                  have s9:=@z80
                                  have s7:=@z71
                                  have s4:=@z31
                                  have s3:=@z21
                                  have s6:=@z38
                                  have s12:=@z100
                                  step*
                                  have hbit16:(i16 != 0#i32)=a.testBit 16:=by
                                    have hi:i16=abs_tick &&& 65536#i32:=by
                                      apply IScalar.eq_of_val_eq
                                      exact i16_post
                                    rw [hi]
                                    have h:=z16 (tick:=abs_tick) (mask:=65536#i32) (k:=16) (by omega) (by decide)
                                    rwa [abs_tick_post] at h
                                  refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 16 a) ?_ ?_
                                  · by_cases hb:a.testBit 16=true
                                    · simp only [hbit16,hb,↓reduceIte]
                                      exact z28 (by norm_num) (by norm_num) hb hratio15 rfl
                                    · have hb':a.testBit 16=false:=by
                                        cases h:a.testBit 16 with
                                       | false =>rfl
                                       | true =>exact absurd h hb
                                      simp only [hbit16,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                      rw [hratio15]
                                      simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                                  · intro ratio16 hratio16
                                    have s14:=@z93
                                    have s13:=@z94
                                    have s11:=@z95
                                    have s18:=@z132
                                    have s19:=@z133
                                    have s15:=@z113
                                    have s17:=@z122
                                    have s8:=@z79
                                    have s16:=@z117
                                    have s5:=@z36
                                    have s2:=@z10
                                    have s0:=@z8
                                    have s1:=@z9
                                    have s9:=@z80
                                    have s7:=@z71
                                    have s4:=@z31
                                    have s3:=@z21
                                    have s6:=@z38
                                    have s12:=@z100
                                    step*
                                    have hbit17:(i17 != 0#i32)=a.testBit 17:=by
                                      have hi:i17=abs_tick &&& 131072#i32:=by
                                        apply IScalar.eq_of_val_eq
                                        exact i17_post
                                      rw [hi]
                                      have h:=z16 (tick:=abs_tick) (mask:=131072#i32) (k:=17) (by omega) (by decide)
                                      rwa [abs_tick_post] at h
                                    refine WP.spec_bind (Pₘ:=fun r:U128=>r.val=z125 17 a) ?_ ?_
                                    · by_cases hb:a.testBit 17=true
                                      · simp only [hbit17,hb,↓reduceIte]
                                        exact z28 (by norm_num) (by norm_num) hb hratio16 rfl
                                      · have hb':a.testBit 17=false:=by
                                          cases h:a.testBit 17 with
                                         | false =>rfl
                                         | true =>exact absurd h hb
                                        simp only [hbit17,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                        rw [hratio16]
                                        simp only [z125,hb',Bool.false_eq_true,↓reduceIte]
                                    · intro ratio17 hratio17
                                      refine WP.spec_bind (Pₘ:=fun i:I32=>i=abs_tick &&& 262144#i32) ?_ ?_
                                      · simp [lift]
                                      · intro i18 hi18
                                        have hbit18:(i18 != 0#i32)=a.testBit 18:=by
                                          rw [hi18]
                                          have h:=z16 (tick:=abs_tick) (mask:=262144#i32) (k:=18) (by omega) (by decide)
                                          rwa [abs_tick_post] at h
                                        by_cases hb:a.testBit 18=true
                                        · simp only [hbit18,hb,↓reduceIte]
                                          refine WP.spec_mono (z28 (by norm_num) (by norm_num) hb hratio17 rfl) ?_
                                          intro r hr
                                          simp [z127,hr]
                                        · have hb':a.testBit 18=false:=by
                                            cases h:a.testBit 18 with
                                           | false =>rfl
                                           | true =>exact absurd h hb
                                          simp only [hbit18,hb',Bool.false_eq_true,↓reduceIte,WP.spec_ok]
                                          simp [z127,hratio17,z125,hb']
theorem z74 {α:Type} {m:Result α} {p:α→Prop}
    (h:m⦃x=>p x⦄):∃ v,m=Result.ok v∧p v:=by
  cases m with
 | ret v =>exact ⟨v,rfl,by simpa using h⟩
 | vis e k =>simp at h
 | div =>simp at h
theorem z2 {t:I32}
    (hlo : -443636≤ t.val) (hhi:t.val≤ 443636) :
    tick_math.sqrt_price_from_tick_index t
     ⦃p=>p.val=if 0≤ t.val then z126 t.val.toNat
        else z127 (-t.val).toNat⦄:=by
  by_cases ht:0≤ t.val
  · simp only [ht,↓reduceIte]
    unfold tick_math.sqrt_price_from_tick_index
    split_ifs with h
    · exact z0 ht hhi
    · exfalso
      scalar_tac
  · simp only [ht,↓reduceIte]
    unfold tick_math.sqrt_price_from_tick_index
    split_ifs with h
    · exfalso
      scalar_tac
    · exact z1 hlo (by omega)
def z148:ℚ:=10001/10000
def z143:ℚ:=10000/10001
def z119 (x y d:ℚ):Prop :=
  (1-d)*y≤ x∧x≤ (1+d)*y
theorem z75 {y d:ℚ} (hy:0≤ y) (hd:0≤ d) :
    z119 y y d:=by
  constructor<;>nlinarith
theorem z76 {x y d e:ℚ} (h:z119 x y d)
    (hy:0≤ y) (hde:d≤ e):z119 x y e:=by
  constructor<;>nlinarith [h.1,h.2]
theorem z83 {x y u v d e:ℚ}
    (hx:z119 x y d) (hu:z119 u v e)
    (hy:0< y) (hv:0< v) (hd:0≤ d) (he:0≤ e)
    (hd1:d≤ 1) (he1:e≤ 1) :
    z119 (x*u) (y*v) (d+e+d*e):=by
  have hx0:0≤ x:=by nlinarith [hx.1]
  have hu0:0≤ u:=by nlinarith [hu.1]
  constructor
  · have h1:(1-d)*y*((1-e)*v)≤ x*u :=
      mul_le_mul hx.1 hu.1 (by nlinarith [hu.1]) (by nlinarith)
    nlinarith [h1,mul_pos hy hv,mul_nonneg hd he]
  · have h1:x*u≤ (1+d)*y*((1+e)*v) :=
      mul_le_mul hx.2 hu.2 hu0 (by nlinarith)
    nlinarith [h1]
theorem z101 {x y d:ℚ} (hx:z119 x y d)
    (hy:0< y) (hd:0≤ d) (hd1:d≤ 1) :
    z119 (x^2) (y^2) (2*d+d^2):=by
  have h:=z83 hx hx hy hy hd hd hd1 hd1
  have e1:x*x=x^2:=by ring
  have e2:y*y=y^2:=by ring
  rw [e1,e2] at h
  exact z76 h (by positivity) (by nlinarith)
theorem z53 {x y d:ℚ} (hy:0< y)
    (h:|x-y|≤ d*y):z119 x y d:=by
  rw [abs_le] at h
  constructor<;>nlinarith [h.1,h.2]
theorem z33 {x:ℚ} (hx:0≤ x) :
    ∀ n:Nat,(n:ℚ)*x< 1→(1+x)^n≤ 1/(1-n*x):=by
  intro n
  induction n with
 | zero =>intro _;norm_num
 | succ n ih  =>
    intro hn
    have hn':(n:ℚ)*x< 1:=by
      have:(n:ℚ)≤ (n+1:Nat):=by exact_mod_cast Nat.le_succ n
      nlinarith [hn,mul_le_mul_of_nonneg_right this hx]
    have hih:=ih hn'
    have hpos1:(0:ℚ)< 1-n*x:=by linarith
    have hpos2:(0:ℚ)< 1-(n+1:Nat)*x:=by
      have:((n+1:Nat):ℚ)=n+1:=by push_cast;ring
      rw [this] at hn ⊢;linarith
    rw [pow_succ]
    calc (1+x)^n*(1+x)≤ (1/(1-n*x))*(1+x):=by
          apply mul_le_mul_of_nonneg_right hih (by linarith)
      _≤ 1/(1-(n+1:Nat)*x):=by
          rw [le_div_iff₀ hpos2,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hpos1]
          have hcast:((n+1:Nat):ℚ)=n+1:=by push_cast;ring
          rw [hcast]
          nlinarith [sq_nonneg x,hx,Nat.cast_nonneg (α:=ℚ) n]
theorem z34 {x:ℚ} (hx:0≤ x) (hx1:x≤ 1) (n:Nat) :
    1-n*x≤ (1-x)^n:=by
  induction n with
 | zero =>norm_num
 | succ n ih  =>
    rw [pow_succ]
    have hcast:((n+1:Nat):ℚ)=n+1:=by push_cast;ring
    rw [hcast]
    have h1:(1-n*x)*(1-x)≤ (1-x)^n*(1-x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [h1,mul_nonneg (Nat.cast_nonneg (α:=ℚ) n) (mul_nonneg hx hx)]
theorem z17 {a b:ℚ} (ha:0≤ a) (hab:a≤ b) (n:Nat) :
    a^n≤ b^n:=pow_le_pow_left₀ ha hab n
theorem z18 {a b:ℚ} (ha:0≤ a) (hb:0≤ b)
    {n:Nat} (hn:n≠ 0) (h:a^n≤ b^n):a≤ b:=by
  by_contra hc
  push Not at hc
  have:=pow_lt_pow_left₀ hc hb hn
  linarith
theorem z54 {a b:Nat} (h:a≤ b) :
    (2:ℚ)^a≤ (2:ℚ)^b :=
  pow_le_pow_right₀ (by norm_num) h
theorem z64 {x y z d e:ℚ}
    (hx:z119 x y d) (hy:z119 y z e)
    (hz:0< z) (hd:0≤ d) (he:0≤ e) (hd1:d≤ 1) (he1:e≤ 1) :
    z119 x z (d+e+d*e):=by
  have hy0:0≤ y:=by nlinarith [hy.1]
  constructor
  · have h1:(1-d)*((1-e)*z)≤ x:=by
      calc (1-d)*((1-e)*z)≤ (1-d)*y :=
            mul_le_mul_of_nonneg_left hy.1 (by linarith)
        _≤ x:=hx.1
    nlinarith [h1,mul_nonneg hd he,hz.le]
  · have h1:x≤ (1+d)*((1+e)*z):=by
      calc x≤ (1+d)*y:=hx.2
        _≤ (1+d)*((1+e)*z) :=
            mul_le_mul_of_nonneg_left hy.2 (by linarith)
    nlinarith [h1]
theorem z65 {x y d c:ℚ} (hx:z119 x y d) (hc:0≤ c) :
    z119 (c*x) (c*y) d:=by
  constructor
  · have:=mul_le_mul_of_nonneg_left hx.1 hc
    nlinarith [this]
  · have:=mul_le_mul_of_nonneg_left hx.2 hc
    nlinarith [this]
theorem z11 {x y e:ℚ} (hx:0< x)
    (he:0≤ e) (he1:e≤ 1/2) (h:|x-y|≤ e*x) :
    z119 x y (2*e):=by
  rw [abs_le] at h
  have hy1:y≤ (1+e)*x:=by nlinarith [h.1]
  have hy2:(1-e)*x≤ y:=by nlinarith [h.2]
  constructor
  · have h1:(1-2*e)*y≤ (1-2*e)*((1+e)*x) :=
      mul_le_mul_of_nonneg_left hy1 (by linarith)
    nlinarith [h1,mul_nonneg he hx.le,mul_nonneg he he]
  · have h1:(1+2*e)*((1-e)*x)≤ (1+2*e)*y :=
      mul_le_mul_of_nonneg_left hy2 (by linarith)
    nlinarith [h1,mul_nonneg he hx.le,mul_nonneg he he]
theorem z130:0< z148:=by norm_num [z148]
theorem z120:0< z143:=by norm_num [z143]
theorem z44 {k:Nat} (hk:k≤ 17) :
    |(z145 (k+1):ℚ)/2^96-((z145 k:ℚ)/2^96)^2|
     ≤ (1/2^90)*((z145 (k+1):ℚ)/2^96):=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5 ∨
    k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13 ∨
    k=14∨k=15∨k=16∨k=17) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>norm_num [z145]
theorem z45 {k:Nat} (hk:k≤ 17) :
    |(z146 (k+1):ℚ)/2^64-((z146 k:ℚ)/2^64)^2|
     ≤ ((2:ℚ)^k/2^64)*((z146 (k+1):ℚ)/2^64):=by
  rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5 ∨
    k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13 ∨
    k=14∨k=15∨k=16∨k=17) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl<;>norm_num [z146]
theorem z46 {k:Nat} (hk:k≤ 17) :
    (3:ℚ)^k/2^80≤ 1/1000000:=by
  rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^80)]
  have h1:(3:ℚ)^k≤ 3^17 :=
    pow_le_pow_right₀ (by norm_num) hk
  norm_num at h1 ⊢
  linarith
theorem z47 {k:Nat} (hk:k≤ 17) :
    (3:ℚ)^k/2^60≤ 1/1000000:=by
  rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^60)]
  have h1:(3:ℚ)^k≤ 3^17 :=
    pow_le_pow_right₀ (by norm_num) hk
  norm_num at h1 ⊢
  linarith
theorem z66 {k:Nat} (hk:k≤ 18) :
    z119 (((z145 k:ℚ)/2^96)^2) (z148^(2^k))
      ((3:ℚ)^k/2^80):=by
  induction k with
 | zero  =>
    norm_num [z119,z148,z145]
 | succ k ih  =>
    have ih':=ih (by omega)
    have hdpos:(0:ℚ)< (z145 (k+1):ℚ)/2^96:=by
      have h:=z135 (k:=k+1) (by omega)
      have h2:(0:ℚ)< z145 (k+1):=by exact_mod_cast (by omega:0< z145 (k+1))
      exact div_pos h2 (by norm_num)
    have hkpos:(0:ℚ)< ((z145 k:ℚ)/2^96)^2:=by
      have h:=z135 (k:=k) (by omega)
      have h2:(0:ℚ)< z145 k:=by exact_mod_cast (by omega:0< z145 k)
      exact pow_pos (div_pos h2 (by norm_num)) _
    have hrel:=z44 (k:=k) (by omega)
    have happ1:z119 ((z145 (k+1):ℚ)/2^96)
        (((z145 k:ℚ)/2^96)^2) (2*(1/2^90)) :=
      z11 hdpos (by norm_num) (by norm_num) hrel
    have happ2:=z101 happ1 hkpos (by norm_num) (by norm_num)
    have hdle:=z46 (k:=k) (by omega)
    have happ3:=z101 ih' (pow_pos z130 _)
      (by exact div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (by linarith)
    have hexp:(z148^(2^k))^2=z148^(2^(k+1)):=by
      rw [← pow_mul]
      congr 1
    rw [hexp] at happ3
    have htrans:=z64 happ2 happ3 (pow_pos z130 _)
      (by norm_num) (by
        have hd0:(0:ℚ)≤ 3^k/2^80 :=
          div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
        nlinarith [hd0,sq_nonneg ((3:ℚ)^k/2^80)]) (by norm_num) (by
        have h2:(2:ℚ)*(3^k/2^80)+(3^k/2^80)^2≤ 1:=by
          nlinarith [hdle,sq_nonneg ((3:ℚ)^k/2^80),
            div_nonneg (pow_nonneg (by norm_num:(0:ℚ)≤ 3) k)
              (by norm_num:(0:ℚ)≤ 2^80)]
        exact h2)
    apply z76 htrans (pow_pos z130 _).le
    have hdeq:(3:ℚ)^(k+1)/2^80=3*(3^k/2^80):=by
      rw [pow_succ];ring
    rw [hdeq]
    have hd0:(0:ℚ)≤ 3^k/2^80:=div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
    have hdge:(1:ℚ)/2^80≤ 3^k/2^80:=by
      rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^80),
        div_mul_cancel₀ _ (by norm_num:(2:ℚ)^80≠ 0)]
      exact one_le_pow₀ (by norm_num)
    have hdd:((3:ℚ)^k/2^80)*(3^k/2^80) ≤
        (1/1000000)*(3^k/2^80) :=
      mul_le_mul_of_nonneg_right hdle hd0
    have hA:(2:ℚ)*(2*(1/2^90))+(2*(1/2^90))^2 ≤
        (3^k/2^80)/2:=by
      nlinarith [hdge]
    have hB:(2:ℚ)*(3^k/2^80)+(3^k/2^80)^2 ≤
        3*(3^k/2^80):=by
      nlinarith [hd0,hdd,sq_nonneg ((3:ℚ)^k/2^80)]
    have hAB:((2:ℚ)*(2*(1/2^90))+(2*(1/2^90))^2) *
        (2*(3^k/2^80)+(3^k/2^80)^2) ≤
        ((3^k/2^80)/2)*(3*(3^k/2^80)) :=
      mul_le_mul hA hB (by nlinarith [hd0,sq_nonneg ((3:ℚ)^k/2^80)])
        (by linarith [hd0])
    nlinarith [hdle,hd0,hdge,hdd,hA,hB,hAB,
      sq_nonneg ((3:ℚ)^k/2^80)]
theorem z67 {k:Nat} (hk:k≤ 18) :
    z119 (((z146 k:ℚ)/2^64)^2) (z143^(2^k))
      ((3:ℚ)^k/2^60):=by
  induction k with
 | zero  =>
    norm_num [z119,z143,z146]
 | succ k ih  =>
    have ih':=ih (by omega)
    have hdpos:(0:ℚ)< (z146 (k+1):ℚ)/2^64:=by
      have h1:0< z146 (k+1):=by
        rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5 ∨
          k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 ∨
          k=13∨k=14∨k=15∨k=16∨k=17) with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
          rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
      have h2:(0:ℚ)< z146 (k+1):=by exact_mod_cast h1
      exact div_pos h2 (by norm_num)
    have hkpos:(0:ℚ)< ((z146 k:ℚ)/2^64)^2:=by
      have h1:0< z146 k:=by
        rcases (by omega:k=0∨k=1∨k=2∨k=3∨k=4∨k=5 ∨
          k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 ∨
          k=13∨k=14∨k=15∨k=16∨k=17) with
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
          rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
      have h2:(0:ℚ)< z146 k:=by exact_mod_cast h1
      exact pow_pos (div_pos h2 (by norm_num)) _
    have hrel:=z45 (k:=k) (by omega)
    have he1:(2:ℚ)^k/2^64≤ 1/1000000:=by
      rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^64)]
      have h1:(2:ℚ)^k≤ 2^17 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at h1 ⊢
      linarith
    have hehalf:(2:ℚ)^k/2^64≤ 1/2:=by linarith [he1]
    have happ1:z119 ((z146 (k+1):ℚ)/2^64)
        (((z146 k:ℚ)/2^64)^2) (2*((2:ℚ)^k/2^64)) :=
      z11 hdpos (by exact div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) hehalf hrel
    have happ2:=z101 happ1 hkpos (by exact mul_nonneg (by norm_num) (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))) (by linarith [hehalf])
    have hdle:=z47 (k:=k) (by omega)
    have happ3:=z101 ih' (pow_pos z120 _)
      (by exact div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)) (by linarith)
    have hexp:(z143^(2^k))^2=z143^(2^(k+1)):=by
      rw [← pow_mul]
      congr 1
    rw [hexp] at happ3
    have htrans:=z64 happ2 happ3 (pow_pos z120 _)
      (by
        have he0:(0:ℚ)≤ 2^k/2^64 :=
          div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
        nlinarith [he0,sq_nonneg ((2:ℚ)^k/2^64)])
      (by
        have hd0:(0:ℚ)≤ 3^k/2^60 :=
          div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
        nlinarith [hd0,sq_nonneg ((3:ℚ)^k/2^60)]) (by
        have h2:(2:ℚ)*(2*(2^k/2^64)) +
            (2*(2^k/2^64))^2≤ 1:=by
          have he0:(0:ℚ)≤ 2^k/2^64:=div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          nlinarith [he1,he0,sq_nonneg ((2:ℚ)^k/2^64)]
        exact h2) (by
        have h2:(2:ℚ)*(3^k/2^60)+(3^k/2^60)^2≤ 1:=by
          nlinarith [hdle,sq_nonneg ((3:ℚ)^k/2^60),
            div_nonneg (pow_nonneg (by norm_num:(0:ℚ)≤ 3) k)
              (by norm_num:(0:ℚ)≤ 2^60)]
        exact h2)
    apply z76 htrans (pow_pos z120 _).le
    have hdeq:(3:ℚ)^(k+1)/2^60=3*(3^k/2^60):=by
      rw [pow_succ];ring
    rw [hdeq]
    have hd0:(0:ℚ)≤ 3^k/2^60:=div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
    have he0:(0:ℚ)≤ 2^k/2^64:=div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
    have hed:(2:ℚ)^k/2^64≤ (3^k/2^60)/16:=by
      rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^64)]
      have h1:(2:ℚ)^k≤ 3^k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h2:(3:ℚ)^k/2^60/16*2^64=3^k:=by ring
      rw [h2]
      exact h1
    have hdd:((3:ℚ)^k/2^60)*(3^k/2^60) ≤
        (1/1000000)*(3^k/2^60) :=
      mul_le_mul_of_nonneg_right hdle hd0
    have hee:((2:ℚ)^k/2^64)*(2^k/2^64) ≤
        (1/1000000)*(2^k/2^64) :=
      mul_le_mul_of_nonneg_right he1 he0
    have hA:(2:ℚ)*(2*(2^k/2^64)) +
        (2*(2^k/2^64))^2≤ (3^k/2^60)/2:=by
      nlinarith [hed,he0,hee,sq_nonneg ((2:ℚ)^k/2^64)]
    have hB:(2:ℚ)*(3^k/2^60)+(3^k/2^60)^2 ≤
        3*(3^k/2^60):=by
      nlinarith [hd0,hdd,sq_nonneg ((3:ℚ)^k/2^60)]
    have hAB:((2:ℚ)*(2*(2^k/2^64)) +
        (2*(2^k/2^64))^2) *
        (2*(3^k/2^60)+(3^k/2^60)^2) ≤
        ((3^k/2^60)/2)*(3*(3^k/2^60)) :=
      mul_le_mul hA hB (by nlinarith [hd0,sq_nonneg ((3:ℚ)^k/2^60)])
        (by linarith [hd0])
    nlinarith [hdle,hd0,he0,hed,hdd,hee,hA,hB,hAB,
      sq_nonneg ((3:ℚ)^k/2^60),sq_nonneg ((2:ℚ)^k/2^64)]
theorem z19 (n s:Nat) :
    n % 2^(s+2)=n % 2^(s+1) +
      (if n.testBit (s+1) then 2^(s+1) else 0):=by
  set P:=2^(s+1) with hPdef
  have hP:0< P:=by rw [hPdef];positivity
  have h22:2^(s+2)=2*P:=by
    rw [hPdef,pow_succ];ring
  set b:=(n/P) % 2 with hbdef
  have hb:b≤ 1:=by
    have:=Nat.mod_lt (n/P) (by norm_num:0< 2)
    omega
  have hdiv:n/P=2*(n/(2*P))+b:=by
    have h1:=Nat.div_add_mod (n/P) 2
    have h2:n/P/2=n/(2*P):=by
      rw [Nat.div_div_eq_div_mul]
      congr 1
    omega
  have hn:n=(n % P+b*P)+(2*P)*(n/(2*P)):=by
    have h1:=Nat.div_add_mod n P
    nlinarith [h1,hdiv]
  have hmod:n % (2*P)=n % P+b*P:=by
    conv_lhs=>rw [hn]
    rw [Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hr:n % P< P:=Nat.mod_lt n hP
    nlinarith [hr,hb,hP]
  rw [h22,hmod]
  have hbit:n.testBit (s+1)=decide (b=1):=by
    rw [z39]
  rw [hbit]
  by_cases hb1:b=1
  · simp [hb1]
  · have hb0:b=0:=by omega
    simp [hb1,hb0]
theorem z55 {r c scale L:Nat}
    (hscale:0< scale) (hL:0< L) (hfloor:L≤ r*c/scale) :
    z119 (((r*c/scale:Nat):ℚ)/scale)
      (((r:ℚ)/scale)*((c:ℚ)/scale)) (1/L):=by
  have hscaleq:(0:ℚ)< scale:=by exact_mod_cast hscale
  have hLq:(0:ℚ)< L:=by exact_mod_cast hL
  have hupper:((r*c/scale:Nat):ℚ)≤ (r:ℚ)*c/scale:=by
    rw [le_div_iff₀ hscaleq]
    have h:=Nat.div_mul_le_self (r*c) scale
    have hq:(((r*c/scale)*scale:Nat):ℚ)≤ ((r*c:Nat):ℚ):=by
      exact_mod_cast h
    push_cast at hq
    nlinarith [hq]
  have hlower:(r:ℚ)*c/scale-1< ((r*c/scale:Nat):ℚ):=by
    have h1:r*c< (r*c/scale+1)*scale:=by
      have hdm:=Nat.div_add_mod (r*c) scale
      have hmod:=Nat.mod_lt (r*c) hscale
      nlinarith [hdm,hmod]
    have h2:(r:ℚ)*c< ((r*c/scale:Nat):ℚ)*scale+scale:=by
      have h1q:((r*c:Nat):ℚ) <
          (((r*c/scale+1)*scale:Nat):ℚ):=by exact_mod_cast h1
      push_cast at h1q
      nlinarith [h1q]
    rw [div_sub_one (ne_of_gt hscaleq),div_lt_iff₀ hscaleq]
    nlinarith [h2]
  have hfloorq:(L:ℚ)≤ ((r*c/scale:Nat):ℚ):=by
    exact_mod_cast hfloor
  set x:ℚ:=((r*c/scale:Nat):ℚ)/scale with hxdef
  set y:ℚ:=((r:ℚ)/scale)*((c:ℚ)/scale) with hydef
  have hy_eq:y=((r:ℚ)*c/scale)/scale:=by
    rw [hydef];ring
  have hx_upper:x≤ y:=by
    rw [hxdef,hy_eq]
    exact div_le_div_of_nonneg_right hupper hscaleq.le
  have hx_lower:y-1/scale< x:=by
    rw [hxdef,hy_eq]
    have h1:((r:ℚ)*c/scale-1)/scale <
        ((r*c/scale:Nat):ℚ)/scale :=
      div_lt_div_of_pos_right hlower hscaleq
    have h2:((r:ℚ)*c/scale-1)/scale =
        ((r:ℚ)*c/scale)/scale-1/scale:=by ring
    rwa [h2] at h1
  have hy_ge:(L:ℚ)/scale≤ y:=by
    rw [hy_eq]
    have h1:(L:ℚ)≤ (r:ℚ)*c/scale:=le_trans hfloorq hupper
    exact div_le_div_of_nonneg_right h1 hscaleq.le
  have hy_pos:0< y:=by
    have:(0:ℚ)< L/scale:=div_pos hLq hscaleq
    linarith
  constructor
  · have hloss:(1/(L:ℚ))*y≥ 1/scale:=by
      rw [ge_iff_le,div_le_iff₀ hscaleq]
      have h1:(1/(L:ℚ))*y*scale≥ (1/L)*L:=by
        have h2:y*scale≥ L:=by
          rw [ge_iff_le,← div_le_iff₀ hscaleq]
          exact hy_ge
        have h3:(1/(L:ℚ))*(y*scale)≥ (1/L)*L :=
          mul_le_mul_of_nonneg_left h2 (by
            exact div_nonneg (by norm_num) hLq.le)
        nlinarith [h3]
      have h4:(1/(L:ℚ))*L=1:=by
        rw [one_div,inv_mul_cancel₀ (ne_of_gt hLq)]
      nlinarith [h1,h4]
    nlinarith [hx_lower,hloss,hy_pos]
  · have h1:(0:ℚ)≤ (1/L)*y :=
      mul_nonneg (div_nonneg (by norm_num) hLq.le) hy_pos.le
    nlinarith [hx_upper,h1]
theorem z29 {s:Nat} (hs:s≤ 18) (n:Nat) :
    z119 (((z124 s n:ℚ)/2^96)^2)
      (z148^(n % 2^(s+1))) ((3:ℚ)^(s+1)/2^70):=by
  induction s with
 | zero  =>
    by_cases hbit:n.testBit 0=true
    · have hmod:n % 2^(0+1)=1:=by
        have h1:(n/2^0) % 2=1:=by
          have h2:=z39 n 0
          rw [hbit] at h2
          simpa using h2.symm
        simpa using h1
      have hratio:z124 0 n=z145 0:=by
        simp [z124,hbit]
      rw [hratio,hmod]
      have happ:=z66 (k:=0) (by norm_num)
      have happ':z119 (((z145 0:ℚ)/2^96)^2) (z148^1)
          (1/2^80):=by
        simpa using happ
      apply z76 happ' (pow_pos z130 _).le
      norm_num
    · have hbit':n.testBit 0=false:=by
        cases hb:n.testBit 0 with
       | false =>rfl
       | true =>exact absurd hb hbit
      have hmod:n % 2^(0+1)=0:=by
        have h1:n % 2≠ 1:=by
          intro hc
          apply hbit
          rw [z39]
          simp [hc]
        have h2:n % 2< 2:=Nat.mod_lt n (by norm_num)
        simp
        omega
      have hratio:z124 0 n=2^96:=by
        simp [z124,hbit']
      rw [hratio,hmod]
      norm_num [z119]
 | succ s ih  =>
    have ih':=ih (by omega)
    by_cases hbit:n.testBit (s+1)=true
    · have hratio:z124 (s+1) n =
          z124 s n*z145 (s+1)/2^96:=by
        simp [z124,hbit]
      have hmod:n % 2^(s+1+1)=n % 2^(s+1)+2^(s+1):=by
        have h1:=z19 n s
        rw [hbit] at h1
        simpa using h1
      have hfloor:z119
          (((z124 s n*z145 (s+1)/2^96:Nat):ℚ)/2^96)
          (((z124 s n:ℚ)/2^96)*((z145 (s+1):ℚ)/2^96))
          (1/2^96):=by
        apply z55 (by norm_num) (by norm_num)
        have h1:2^96≤ z124 (s+1) n :=
          z107 (by omega)
        rwa [hratio] at h1
      have hxy_pos:(0:ℚ) <
          ((z124 s n:ℚ)/2^96)*((z145 (s+1):ℚ)/2^96):=by
        apply mul_pos
        · have h1:2^96≤ z124 s n:=z107 (by omega)
          have h2:(0:ℚ)< z124 s n:=by
            exact_mod_cast (by omega:0< z124 s n)
          exact div_pos h2 (by norm_num)
        · have h1:2^96≤ z145 (s+1):=z135 (by omega)
          have h2:(0:ℚ)< z145 (s+1):=by
            exact_mod_cast (by omega:0< z145 (s+1))
          exact div_pos h2 (by norm_num)
      have hfloor_sq:=z101 hfloor hxy_pos (by norm_num) (by norm_num)
      have hconst:=z66 (k:=s+1) (by omega)
      have hprod:=z83 ih' hconst (pow_pos z130 _)
        (pow_pos z130 _)
        (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
        (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
        (by
          have h1:(3:ℚ)^(s+1)≤ 3^18 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^70)]
          norm_num at h1 ⊢
          linarith)
        (by
          have h1:(3:ℚ)^(s+1)≤ 3^18 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^80)]
          norm_num at h1 ⊢
          linarith)
      have hexp:z148^(n % 2^(s+1))*z148^(2^(s+1)) =
          z148^(n % 2^(s+1+1)):=by
        rw [← pow_add,hmod]
      rw [hexp] at hprod
      have hsq_eq:((z124 s n:ℚ)/2^96)^2 *
          ((z145 (s+1):ℚ)/2^96)^2 =
          (((z124 s n:ℚ)/2^96) *
            ((z145 (s+1):ℚ)/2^96))^2:=by ring
      rw [hsq_eq] at hprod
      have htrans:=z64 hfloor_sq hprod (pow_pos z130 _)
        (by norm_num)
        (by
          have hd0:(0:ℚ)≤ 3^(s+1)/2^70 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          have hc0:(0:ℚ)≤ 3^(s+1)/2^80 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          nlinarith [hd0,hc0,mul_nonneg hd0 hc0])
        (by norm_num)
        (by
          have hd:(3:ℚ)^(s+1)/2^70≤ 1/1000000:=by
            rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^70)]
            have h1:(3:ℚ)^(s+1)≤ 3^18 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at h1 ⊢
            linarith
          have hc:(3:ℚ)^(s+1)/2^80≤ 1/1000000:=by
            rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^80)]
            have h1:(3:ℚ)^(s+1)≤ 3^18 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            norm_num at h1 ⊢
            linarith
          have hd0:(0:ℚ)≤ 3^(s+1)/2^70 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          have hc0:(0:ℚ)≤ 3^(s+1)/2^80 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          nlinarith [hd,hc,hd0,hc0,mul_nonneg hd0 hc0])
      rw [hratio]
      apply z76 htrans (pow_pos z130 _).le
      have hdeq:(3:ℚ)^(s+1+1)/2^70 =
          3*(3^(s+1)/2^70):=by
        rw [pow_succ];ring
      rw [hdeq]
      have hd0:(0:ℚ)≤ 3^(s+1)/2^70 :=
        div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
      have hd:(3:ℚ)^(s+1)/2^70≤ 1/1000000:=by
        rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^70)]
        have h1:(3:ℚ)^(s+1)≤ 3^18 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1 ⊢
        linarith
      have hc_eq:(3:ℚ)^(s+1)/2^80 =
          (3^(s+1)/2^70)/1024:=by ring
      have hdge:(3:ℚ)/2^70≤ 3^(s+1)/2^70:=by
        rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^70),
          div_mul_cancel₀ _ (by norm_num:(2:ℚ)^70≠ 0)]
        have h1:(3:ℚ)≤ 3^(s+1):=by
          calc (3:ℚ)=3^1:=by norm_num
            _≤ 3^(s+1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
        exact h1
      nlinarith [hd,hd0,hc_eq,hdge,
        mul_nonneg hd0 hd0,sq_nonneg ((3:ℚ)^(s+1)/2^70)]
    · have hbit':n.testBit (s+1)=false:=by
        cases hb:n.testBit (s+1) with
       | false =>rfl
       | true =>exact absurd hb hbit
      have hratio:z124 (s+1) n=z124 s n:=by
        simp [z124,hbit']
      have hmod:n % 2^(s+1+1)=n % 2^(s+1):=by
        have h1:=z19 n s
        rw [hbit'] at h1
        simpa using h1
      rw [hratio,hmod]
      apply z76 ih' (pow_pos z130 _).le
      have hdeq:(3:ℚ)^(s+1+1)/2^70 =
          3*(3^(s+1)/2^70):=by
        rw [pow_succ];ring
      rw [hdeq]
      have hd0:(0:ℚ)≤ 3^(s+1)/2^70 :=
        div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
      linarith
theorem z12 {s t a:Nat} (hst:s≤ t) (ht:t≤ 18) :
    z125 t a≤ z125 s a:=by
  induction t with
 | zero  =>
    have:s=0:=by omega
    subst this
    exact le_rfl
 | succ t ih  =>
    rcases Nat.eq_or_lt_of_le hst with rfl|hlt
    · exact le_rfl
    · have ih':=ih (by omega) (by omega)
      have hstep:z125 (t+1) a≤ z125 t a:=by
        by_cases hbit:a.testBit (t+1)=true
        · have hratio:z125 (t+1) a =
              z125 t a*z146 (t+1)/2^64:=by
            simp [z125,hbit]
          rw [hratio]
          apply Nat.div_le_of_le_mul
          have hc:z146 (t+1)≤ 2^64:=z136 (by omega)
          nlinarith [hc,Nat.zero_le (z125 t a)]
        · have hbit':a.testBit (t+1)=false:=by
            cases hb:a.testBit (t+1) with
           | false =>rfl
           | true =>exact absurd hb hbit
          have hratio:z125 (t+1) a=z125 t a:=by
            simp [z125,hbit']
          rw [hratio]
      exact le_trans hstep ih'
theorem z68 {s a:Nat} (hs:s≤ 18) (ha:a≤ 443636) :
    4295048016≤ z125 s a:=by
  have h1:z125 18 a≤ z125 s a :=
    z12 hs le_rfl
  have h2:4295048016≤ z125 18 a:=by
    by_cases haeq:a=443636
    · subst haeq
      decide
    · have hlt:z127 443636< z127 a :=
        z27 (by omega) le_rfl
      have hval:z127 443636=4295048016:=by decide
      simp only [z127] at hlt hval
      omega
  omega
theorem z30 {s:Nat} (hs:s≤ 18) {a:Nat}
    (ha:a≤ 443636) :
    z119 (((z125 s a:ℚ)/2^64)^2)
      (z143^(a % 2^(s+1)))
      (((s:ℚ)+1)/2^30+(3:ℚ)^(s+1)/2^58):=by
  induction s with
 | zero  =>
    by_cases hbit:a.testBit 0=true
    · have hmod:a % 2^(0+1)=1:=by
        have h1:(a/2^0) % 2=1:=by
          have h2:=z39 a 0
          rw [hbit] at h2
          simpa using h2.symm
        simpa using h1
      have hratio:z125 0 a=z146 0:=by
        simp [z125,hbit]
      rw [hratio,hmod]
      have happ:=z67 (k:=0) (by norm_num)
      have happ':z119 (((z146 0:ℚ)/2^64)^2) (z143^1)
          (1/2^60):=by
        simpa using happ
      apply z76 happ' (pow_pos z120 _).le
      norm_num
    · have hbit':a.testBit 0=false:=by
        cases hb:a.testBit 0 with
       | false =>rfl
       | true =>exact absurd hb hbit
      have hmod:a % 2^(0+1)=0:=by
        have h1:a % 2≠ 1:=by
          intro hc
          apply hbit
          rw [z39]
          simp [hc]
        have h2:a % 2< 2:=Nat.mod_lt a (by norm_num)
        simp
        omega
      have hratio:z125 0 a=2^64:=by
        simp [z125,hbit']
      rw [hratio,hmod]
      norm_num [z119]
 | succ s ih  =>
    have ih':=ih (by omega)
    by_cases hbit:a.testBit (s+1)=true
    · have hratio:z125 (s+1) a =
          z125 s a*z146 (s+1)/2^64:=by
        simp [z125,hbit]
      have hmod:a % 2^(s+1+1)=a % 2^(s+1)+2^(s+1):=by
        have h1:=z19 a s
        rw [hbit] at h1
        simpa using h1
      have hfloor:z119
          (((z125 s a*z146 (s+1)/2^64:Nat):ℚ)/2^64)
          (((z125 s a:ℚ)/2^64)*((z146 (s+1):ℚ)/2^64))
          (1/4295048016):=by
        apply z55 (by norm_num) (by norm_num)
        have h1:4295048016≤ z125 (s+1) a :=
          z68 (by omega) ha
        rwa [hratio] at h1
      have hxy_pos:(0:ℚ) <
          ((z125 s a:ℚ)/2^64)*((z146 (s+1):ℚ)/2^64):=by
        apply mul_pos
        · have h1:4295048016≤ z125 s a :=
            z68 (by omega) ha
          have h2:(0:ℚ)< z125 s a:=by
            exact_mod_cast (by omega:0< z125 s a)
          exact div_pos h2 (by norm_num)
        · have h1:0< z146 (s+1):=by
            rcases (by omega:s=0∨s=1∨s=2∨s=3∨s=4 ∨
              s=5∨s=6∨s=7∨s=8∨s=9∨s=10∨s=11 ∨
              s=12∨s=13∨s=14∨s=15∨s=16∨s=17) with
              rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
              rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>decide
          have h2:(0:ℚ)< z146 (s+1):=by exact_mod_cast h1
          exact div_pos h2 (by norm_num)
      have hfloor_sq:=z101 hfloor hxy_pos (by norm_num) (by norm_num)
      have hconst:=z67 (k:=s+1) (by omega)
      have hd_small:((s:ℚ)+1)/2^30+(3:ℚ)^(s+1)/2^58 ≤
          1/1000000:=by
        have h1:((s:ℚ)+1)≤ 18:=by
          have:s≤ 17:=by omega
          exact_mod_cast (by omega:s+1≤ 18)
        have h2:(3:ℚ)^(s+1)≤ 3^18 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3:((s:ℚ)+1)/2^30≤ 18/2^30 :=
          div_le_div_of_nonneg_right h1 (by norm_num)
        have h4:(3:ℚ)^(s+1)/2^58≤ 3^18/2^58 :=
          div_le_div_of_nonneg_right h2 (by norm_num)
        norm_num at h3 h4 ⊢
        linarith
      have hc_small:(3:ℚ)^(s+1)/2^60≤ 1/1000000:=by
        rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^60)]
        have h1:(3:ℚ)^(s+1)≤ 3^18 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1 ⊢
        linarith
      have hprod:=z83 ih' hconst (pow_pos z120 _)
        (pow_pos z120 _)
        (by
          have h1:(0:ℚ)≤ ((s:ℚ)+1)/2^30 :=
            div_nonneg (by
              have:(0:ℚ)≤ s:=by exact_mod_cast Nat.zero_le s
              linarith) (by norm_num)
          have h2:(0:ℚ)≤ (3:ℚ)^(s+1)/2^58 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          linarith)
        (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
        (by linarith [hd_small])
        (by linarith [hc_small])
      have hexp:z143^(a % 2^(s+1))*z143^(2^(s+1)) =
          z143^(a % 2^(s+1+1)):=by
        rw [← pow_add,hmod]
      rw [hexp] at hprod
      have hsq_eq:((z125 s a:ℚ)/2^64)^2 *
          ((z146 (s+1):ℚ)/2^64)^2 =
          (((z125 s a:ℚ)/2^64) *
            ((z146 (s+1):ℚ)/2^64))^2:=by ring
      rw [hsq_eq] at hprod
      have htrans:=z64 hfloor_sq hprod (pow_pos z120 _)
        (by norm_num)
        (by
          have hd0:(0:ℚ)≤ ((s:ℚ)+1)/2^30 +
              (3:ℚ)^(s+1)/2^58:=by
            have h1:(0:ℚ)≤ ((s:ℚ)+1)/2^30 :=
              div_nonneg (by
                have:(0:ℚ)≤ s:=by exact_mod_cast Nat.zero_le s
                linarith) (by norm_num)
            have h2:(0:ℚ)≤ (3:ℚ)^(s+1)/2^58 :=
              div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
            linarith
          have hc0:(0:ℚ)≤ (3:ℚ)^(s+1)/2^60 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          nlinarith [hd0,hc0,mul_nonneg hd0 hc0])
        (by norm_num)
        (by
          have hd0:(0:ℚ)≤ ((s:ℚ)+1)/2^30 +
              (3:ℚ)^(s+1)/2^58:=by
            have h1:(0:ℚ)≤ ((s:ℚ)+1)/2^30 :=
              div_nonneg (by
                have:(0:ℚ)≤ s:=by exact_mod_cast Nat.zero_le s
                linarith) (by norm_num)
            have h2:(0:ℚ)≤ (3:ℚ)^(s+1)/2^58 :=
              div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
            linarith
          have hc0:(0:ℚ)≤ (3:ℚ)^(s+1)/2^60 :=
            div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
          nlinarith [hd_small,hc_small,hd0,hc0,mul_nonneg hd0 hc0])
      rw [hratio]
      apply z76 htrans (pow_pos z120 _).le
      have hcast:((s+1:Nat):ℚ)=(s:ℚ)+1:=by push_cast;ring
      rw [hcast]
      have hd0:(0:ℚ)≤ ((s:ℚ)+1)/2^30 +
          (3:ℚ)^(s+1)/2^58:=by
        have h1:(0:ℚ)≤ ((s:ℚ)+1)/2^30 :=
          div_nonneg (by
            have:(0:ℚ)≤ s:=by exact_mod_cast Nat.zero_le s
            linarith) (by norm_num)
        have h2:(0:ℚ)≤ (3:ℚ)^(s+1)/2^58 :=
          div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
        linarith
      have hc0:(0:ℚ)≤ (3:ℚ)^(s+1)/2^60 :=
        div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
      have hc_eq:(3:ℚ)^(s+1)/2^60 =
          ((3:ℚ)^(s+1)/2^58)/4:=by ring
      have hnext_eq:(3:ℚ)^(s+1+1)/2^58 =
          3*((3:ℚ)^(s+1)/2^58):=by
        rw [pow_succ];ring
      rw [hnext_eq]
      nlinarith [hd_small,hc_small,hd0,hc0,hc_eq,
        mul_nonneg hd0 hc0,mul_nonneg hd0 hd0]
    · have hbit':a.testBit (s+1)=false:=by
        cases hb:a.testBit (s+1) with
       | false =>rfl
       | true =>exact absurd hb hbit
      have hratio:z125 (s+1) a=z125 s a:=by
        simp [z125,hbit']
      have hmod:a % 2^(s+1+1)=a % 2^(s+1):=by
        have h1:=z19 a s
        rw [hbit'] at h1
        simpa using h1
      rw [hratio,hmod]
      apply z76 ih' (pow_pos z120 _).le
      have hcast:((s+1:Nat):ℚ)=(s:ℚ)+1:=by push_cast;ring
      rw [hcast]
      have hnext_eq:(3:ℚ)^(s+1+1)/2^58 =
          3*((3:ℚ)^(s+1)/2^58):=by
        rw [pow_succ];ring
      rw [hnext_eq]
      have h1:(0:ℚ)≤ (3:ℚ)^(s+1)/2^58 :=
        div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
      linarith
def z131 (t:Int):Nat :=
  if 0≤ t then z126 t.toNat else z127 (-t).toNat
def z140 (t:Int):ℚ :=
  if 0≤ t then z148^t.toNat else z143^(-t).toNat
theorem z56 {t:Int} (hlo : -443636≤ t) (hhi:t≤ 443636) :
    z119 ((z131 t:ℚ)^2) ((2:ℚ)^128*z140 t)
      (1/2^25):=by
  by_cases ht:0≤ t
  · have hn:t.toNat≤ 443636:=by omega
    have hmod:t.toNat % 2^(18+1)=t.toNat :=
      Nat.mod_eq_of_lt (by omega)
    have hratio:=z29 (s:=18) le_rfl t.toNat
    rw [hmod] at hratio
    have hscaled:=z65 hratio
      (c:=(2:ℚ)^128) (by norm_num)
    have hprice_eq:z131 t=z126 t.toNat:=by
      simp [z131,ht]
    have hbpow_eq:z140 t=z148^t.toNat:=by
      simp [z140,ht]
    rw [hprice_eq,hbpow_eq]
    have hy_pos:(0:ℚ)< (2:ℚ)^64 *
        ((z124 18 t.toNat:ℚ)/2^96):=by
      apply mul_pos (by norm_num)
      have h1:2^96≤ z124 18 t.toNat:=z107 le_rfl
      have h2:(0:ℚ)< z124 18 t.toNat:=by
        exact_mod_cast (by omega:0< z124 18 t.toNat)
      exact div_pos h2 (by norm_num)
    have hfloor_app:z119 (z126 t.toNat:ℚ)
        ((2:ℚ)^64*((z124 18 t.toNat:ℚ)/2^96))
        (1/2^64):=by
      have hupper:(z126 t.toNat:ℚ) ≤
          (2:ℚ)^64*((z124 18 t.toNat:ℚ)/2^96):=by
        have h1:z126 t.toNat≤ z124 18 t.toNat/2^32:=le_rfl
        have h2:((z124 18 t.toNat/2^32:Nat):ℚ) ≤
            (z124 18 t.toNat:ℚ)/2^32:=by
          rw [le_div_iff₀ (by norm_num:(0:ℚ)< 2^32)]
          have h:=Nat.div_mul_le_self (z124 18 t.toNat) (2^32)
          have hq:(((z124 18 t.toNat/2^32)*2^32:Nat):ℚ) ≤
              ((z124 18 t.toNat:Nat):ℚ):=by exact_mod_cast h
          push_cast at hq
          nlinarith [hq]
        have h3:(z126 t.toNat:ℚ) =
            ((z124 18 t.toNat/2^32:Nat):ℚ):=rfl
        rw [h3]
        have h4:(z124 18 t.toNat:ℚ)/2^32 =
            (2:ℚ)^64*((z124 18 t.toNat:ℚ)/2^96):=by ring
        rwa [h4] at h2
      have hlower:(2:ℚ)^64 *
            ((z124 18 t.toNat:ℚ)/2^96)-1 <
          (z126 t.toNat:ℚ):=by
        have h1:z124 18 t.toNat <
            (z124 18 t.toNat/2^32+1)*2^32:=by
          have hdm:=Nat.div_add_mod (z124 18 t.toNat) (2^32)
          have hmod2:=Nat.mod_lt (z124 18 t.toNat)
            (by norm_num:0< 2^32)
          nlinarith [hdm,hmod2]
        have h2:(z124 18 t.toNat:ℚ) <
            ((z126 t.toNat:ℚ)+1)*2^32:=by
          have hq:((z124 18 t.toNat:Nat):ℚ) <
              (((z124 18 t.toNat/2^32+1)*2^32:Nat):ℚ):=by
            exact_mod_cast h1
          push_cast at hq
          have h3:(z126 t.toNat:ℚ) =
              ((z124 18 t.toNat/2^32:Nat):ℚ):=rfl
          nlinarith [hq,h3]
        have h4:(2:ℚ)^64*((z124 18 t.toNat:ℚ)/2^96) =
            (z124 18 t.toNat:ℚ)/2^32:=by ring
        rw [h4,div_sub_one (by norm_num:(2:ℚ)^32≠ 0),
          div_lt_iff₀ (by norm_num:(0:ℚ)< 2^32)]
        nlinarith [h2]
      have hy_ge:(2:ℚ)^64≤ (2:ℚ)^64 *
          ((z124 18 t.toNat:ℚ)/2^96):=by
        have h1:(1:ℚ)≤ (z124 18 t.toNat:ℚ)/2^96:=by
          rw [le_div_iff₀ (by norm_num:(0:ℚ)< 2^96)]
          have h2:2^96≤ z124 18 t.toNat:=z107 le_rfl
          have hq:((2^96:Nat):ℚ) ≤
              ((z124 18 t.toNat:Nat):ℚ):=by exact_mod_cast h2
          push_cast at hq
          nlinarith [hq]
        nlinarith [h1]
      constructor<;>nlinarith [hupper,hlower,hy_ge,hy_pos]
    have hfloor_sq:=z101 hfloor_app hy_pos (by norm_num)
      (by norm_num)
    have hy_sq:((2:ℚ)^64 *
        ((z124 18 t.toNat:ℚ)/2^96))^2 =
        (2:ℚ)^128*(((z124 18 t.toNat:ℚ)/2^96)^2):=by
      ring
    rw [hy_sq] at hfloor_sq
    have htrans:=z64 hfloor_sq hscaled
      (by
        apply mul_pos (by norm_num) (pow_pos z130 _))
      (by norm_num)
      (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
      (by norm_num)
      (by
        rw [div_le_iff₀ (by norm_num:(0:ℚ)< 2^70)]
        norm_num)
    apply z76 htrans
      (by
        have:(0:ℚ)≤ (2:ℚ)^128*z148^t.toNat :=
          mul_nonneg (by norm_num) (pow_nonneg z130.le _)
        exact this)
    norm_num
  · have ha:(-t).toNat≤ 443636:=by omega
    have hmod:(-t).toNat % 2^(18+1)=(-t).toNat :=
      Nat.mod_eq_of_lt (by omega)
    have hratio:=z30 (s:=18) le_rfl ha
    rw [hmod] at hratio
    have hscaled:=z65 hratio
      (c:=(2:ℚ)^128) (by norm_num)
    have hprice_eq:z131 t=z127 (-t).toNat:=by
      simp [z131,ht]
    have hbpow_eq:z140 t=z143^(-t).toNat:=by
      simp [z140,ht]
    rw [hprice_eq,hbpow_eq]
    have hsq_eq:(z127 (-t).toNat:ℚ)^2 =
        (2:ℚ)^128*(((z125 18 (-t).toNat:ℚ)/2^64)^2):=by
      have h1:(z127 (-t).toNat:ℚ) =
          (z125 18 (-t).toNat:ℚ):=rfl
      rw [h1]
      ring
    rw [hsq_eq]
    apply z76 hscaled
      (by
        have:(0:ℚ)≤ (2:ℚ)^128*z143^(-t).toNat :=
          mul_nonneg (by norm_num) (pow_nonneg z120.le _)
        exact this)
    norm_num
theorem z77 {a b:Int} (ha : -443636≤ a) (hab:a≤ b)
    (hb:b≤ 443636):z131 a≤ z131 b:=by
  by_cases ha0:0≤ a<;>by_cases hb0:0≤ b
  · simp only [z131,ha0,hb0,↓reduceIte]
    by_cases heq:a=b
    · subst heq;exact le_rfl
    · exact le_of_lt (z25 (by omega) (by omega))
  · omega
  · simp only [z131,ha0,hb0,↓reduceIte]
    have h1:z127 (-a).toNat< 2^64 :=
      z111 (by omega) (by omega)
    have h2:2^64≤ z126 b.toNat:=z110 _
    omega
  · simp only [z131,ha0,hb0,↓reduceIte]
    by_cases heq:a=b
    · subst heq;exact le_rfl
    · exact le_of_lt (z27 (by omega) (by omega))
def z112 (st:Nat × Nat × Nat):Nat × Nat × Nat :=
  let g:=st.1
  let L:=st.2.1
  let H:=st.2.2
  let b:=if 2^257≤ H^2 then 1 else 0
  (2*g+b,L^2/2^(128+b),(H^2+2^(128+b)-1)/2^(128+b))
def z114:Nat→Nat × Nat × Nat
 | 0 =>(0,10001*2^128/10000,10001*2^128/10000+1)
 | i+1 =>z112 (z114 i)
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
theorem z102 {i:Nat} (hi:i≤ 44) :
    let st:=z114 i
    st.2.2≤ 2^129∧st.2.1≤ st.2.2 ∧
    2^128-2*3^i≤ st.2.1∧st.2.2-st.2.1≤ 2*3^i-1 ∧
    (st.2.1:ℚ)/2^128≤ z148^(2^i)/2^st.1 ∧
    z148^(2^i)/2^st.1≤ (st.2.2:ℚ)/2^128:=by
  induction i with
 | zero  =>
    show (10001*2^128/10000+1≤ 2^129) ∧
      (10001*2^128/10000≤ 10001*2^128/10000+1) ∧
      (2^128-2*3^0≤ 10001*2^128/10000) ∧
      (10001*2^128/10000+1-10001*2^128/10000≤ 2*3^0-1) ∧
      ((10001*2^128/10000:Nat):ℚ)/2^128≤ z148^(2^0)/2^0 ∧
      z148^(2^0)/2^0≤ ((10001*2^128/10000+1:Nat):ℚ)/2^128
    refine ⟨by decide,by omega,?_,by omega,?_,?_⟩
    · have h1:2^128≤ 10001*2^128/10000:=by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        nlinarith [Nat.zero_le (2^128)]
      omega
    · have hupper:((10001*2^128/10000:Nat):ℚ) ≤
          (10001:ℚ)*2^128/10000:=by
        rw [le_div_iff₀ (by norm_num:(0:ℚ)< 10000)]
        have h:=Nat.div_mul_le_self (10001*2^128) 10000
        have hq:(((10001*2^128/10000)*10000:Nat):ℚ) ≤
            ((10001*2^128:Nat):ℚ):=by exact_mod_cast h
        push_cast at hq
        nlinarith [hq]
      have h1:((10001*2^128/10000:Nat):ℚ)/2^128≤ z148:=by
        have h2:((10001*2^128/10000:Nat):ℚ)/2^128 ≤
            ((10001:ℚ)*2^128/10000)/2^128 :=
          div_le_div_of_nonneg_right hupper (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
        have h3:((10001:ℚ)*2^128/10000)/2^128=z148:=by
          rw [z148];ring
        rwa [h3] at h2
      have hB0:z148^(2^0)/2^(0:Nat)=z148:=by norm_num
      rw [hB0];exact h1
    · have hlower:(10001:ℚ)*2^128/10000 <
          ((10001*2^128/10000:Nat):ℚ)+1:=by
        have h1:10001*2^128 <
            (10001*2^128/10000+1)*10000:=by
          have hdm:=Nat.div_add_mod (10001*2^128) 10000
          have hmod:=Nat.mod_lt (10001*2^128) (show 0< 10000 by norm_num)
          nlinarith [hdm,hmod]
        have hq:((10001*2^128:Nat):ℚ) <
            (((10001*2^128/10000+1)*10000:Nat):ℚ):=by
          exact_mod_cast h1
        push_cast at hq
        rw [div_lt_iff₀ (by norm_num:(0:ℚ)< 10000)]
        nlinarith [hq]
      have h1:z148 ≤
          (((10001*2^128/10000:Nat):ℚ)+1)/2^128:=by
        have h2:((10001:ℚ)*2^128/10000)/2^128 ≤
            (((10001*2^128/10000:Nat):ℚ)+1)/2^128 :=
          div_le_div_of_nonneg_right hlower.le (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
        have h3:((10001:ℚ)*2^128/10000)/2^128=z148:=by
          rw [z148];ring
        rwa [h3] at h2
      have hcast:((10001*2^128/10000+1:Nat):ℚ) =
          ((10001*2^128/10000:Nat):ℚ)+1:=by push_cast;ring
      have hB0:z148^(2^0)/2^(0:Nat)=z148:=by norm_num
      rw [hB0,hcast];exact h1
 | succ i ih  =>
    have ih':=ih (by omega)
    obtain ⟨hH,hLH,hLlo,hwidth,hlo,hhi⟩:=ih'
    obtain ⟨g,L,H,hst⟩:∃ g L H,z114 i=(g,L,H) :=
      ⟨_,_,_,rfl⟩
    rw [hst] at hH hLH hLlo hwidth hlo hhi
    dsimp only at hH hLH hLlo hwidth hlo hhi
    by_cases hb:2^257≤ H^2
    · have hstep:z114 (i+1) =
          (2*g+1,L^2/2^129,(H^2+2^129-1)/2^129):=by
        have h1:z114 (i+1)=z112 (g,L,H):=by
          rw [show z114 (i+1)=z112 (z114 i) from rfl,
            hst]
        rw [h1]
        show (2*g+(if 2^257≤ H^2 then 1 else 0),
          L^2/2^(128+(if 2^257≤ H^2 then 1 else 0)),
          (H^2+2^(128+(if 2^257≤ H^2 then 1 else 0))-1) /
            2^(128+(if 2^257≤ H^2 then 1 else 0)))=_
        rw [if_pos hb]
      rw [hstep]
      dsimp only
      have h3i:3^i≤ 3^44:=Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3pos:0< 3^i:=Nat.pow_pos (by norm_num)
      have hD:H-L≤ 2*3^i-1:=hwidth
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · have hlt:(H^2+2^129-1)/2^129< 2^129+1:=by
          rw [Nat.div_lt_iff_lt_mul
            (show 0< (2:Nat)^129 from Nat.pow_pos (by norm_num))]
          have hH2:H^2≤ (2^129)^2 :=
            Nat.pow_le_pow_left hH 2
          have hexp:(2^129+1)*(2:Nat)^129 =
              (2^129)^2+2^129:=by ring
          rw [hexp]
          have hpos:0< (2:Nat)^129 :=
            Nat.pow_pos (show 0< 2 by norm_num)
          omega
        omega
      · apply Nat.div_le_div_right
        have h1:L^2≤ H^2:=Nat.pow_le_pow_left hLH 2
        have h2:H^2≤ H^2+2^129-1:=by
          have hpos:0< (2:Nat)^129 :=
            Nat.pow_pos (show 0< 2 by norm_num)
          omega
        exact le_trans h1 h2
      · rw [Nat.le_div_iff_mul_le (show 0< (2:Nat)^129 from Nat.pow_pos (by norm_num))]
        have hLD:H≤ L+(2*3^i-1):=by omega
        have hsq:H^2≤ (L+(2*3^i-1))^2 :=
          Nat.pow_le_pow_left hLD 2
        have hLle:L≤ 2^129:=le_trans hLH hH
        have hD2:(2*3^i-1)^2≤ 3^i*2^128:=by
          have h1:(2*3^i-1)^2≤ (2*3^i)^2 :=
            Nat.pow_le_pow_left (by omega) 2
          have h2:4*3^i≤ 2^128:=by
            have h3:3^44≤ 2^70:=by decide
            have h4:(4:Nat)*2^70≤ 2^128:=by
              rw [show (4:Nat)=2^2 from rfl,← pow_add]
              exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
            nlinarith [h3i,h3,h4]
          have h5:(2*3^i)^2=3^i*(4*3^i):=by ring
          exact le_trans h1 (h5 ▸ Nat.mul_le_mul_left (3^i) h2)
        have hLDprod:2*L*(2*3^i-1)≤ 2*3^i*2^130:=by
          have h1:2*L*(2*3^i-1)≤ (2*2^129)*(2*3^i) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2:(2*2^129:Nat)*(2*3^i)=2*3^i*2^130:=by
            rw [show (2:Nat)^130=2*2^129 from by rw [pow_succ']]
            ring
          rwa [h2] at h1
        have hsqexp:H^2≤ L^2+2*L*(2*3^i-1) +
            (2*3^i-1)^2:=by
          have h1:=hsq
          ring_nf at h1 ⊢
          nlinarith [h1]
        rw [Nat.sub_mul]
        have h3succ:3^(i+1)=3*3^i:=by rw [pow_succ];ring
        have hpow257:(2:Nat)^128*2^129=2^257:=by rw [← pow_add]
        have hsmall:3^i*2^128≤ 3^i*2^130 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
        have hsub_le:2*3^(i+1)*2^129≤ 2^128*2^129:=by
          apply Nat.mul_le_mul_right
          have h3:3^44≤ 2^70:=by decide
          nlinarith [h3i,h3,h3succ]
        omega
      · have hL'le:L^2/2^129≤ (H^2+2^129-1)/2^129 :=
          Nat.div_le_div_right (by
            have h1:L^2≤ H^2:=Nat.pow_le_pow_left hLH 2
            have h2:H^2≤ H^2+2^129-1:=by
              have hpos:0< (2:Nat)^129 :=
                Nat.pow_pos (show 0< 2 by norm_num)
              omega
            exact le_trans h1 h2)
        have hH':((H^2+2^129-1)/2^129)*2^129 ≤
            H^2+2^129-1 :=
          Nat.div_mul_le_self _ _
        have hL':L^2< (L^2/2^129+1)*2^129:=by
          have hdm:=Nat.div_add_mod (L^2) (2^129)
          have hmod:=Nat.mod_lt (L^2) (show 0< (2:Nat)^129 from Nat.pow_pos (by norm_num))
          nlinarith [hdm,hmod]
        have hdiff:((H^2+2^129-1)/2^129 -
            L^2/2^129)*2^129 ≤
            (H-L)*(H+L)+2*2^129:=by
          have h1:H^2=L^2+(H-L)*(H+L):=by
            obtain ⟨d,hd⟩:=Nat.le.dest hLH
            rw [← hd]
            have hd2:L+d-L=d:=by omega
            rw [hd2]
            ring
          have hsubmul:=Nat.sub_mul ((H^2+2^129-1)/2^129)
            (L^2/2^129) (2^129)
          have hmul_le:L^2/2^129*2^129 ≤
              (H^2+2^129-1)/2^129*2^129 :=
            Nat.mul_le_mul_right _ hL'le
          have hL'2:L^2≤ L^2/2^129*2^129+(2^129-1):=by
            have htmp:=hL'
            rw [add_mul,one_mul] at htmp
            have hpos:0< (2:Nat)^129 :=
              Nat.pow_pos (show 0< 2 by norm_num)
            omega
          have hkey:((H^2+2^129-1)/2^129 -
                L^2/2^129)*2^129+L^2 ≤
              H^2+2*2^129:=by
            have hsum:((H^2+2^129-1)/2^129 -
                  L^2/2^129)*2^129 +
                L^2/2^129*2^129 =
                (H^2+2^129-1)/2^129*2^129:=by
              rw [hsubmul]
              exact Nat.sub_add_cancel hmul_le
            have hpos:0< (2:Nat)^129 :=
              Nat.pow_pos (show 0< 2 by norm_num)
            calc ((H^2+2^129-1)/2^129 -
                    L^2/2^129)*2^129+L^2
               ≤ ((H^2+2^129-1)/2^129 -
                    L^2/2^129)*2^129 +
                  (L^2/2^129*2^129+(2^129-1)) :=
                  Nat.add_le_add_left hL'2 _
              _≤ H^2+2*2^129:=by
                  have htmp:((H^2+2^129-1)/2^129 -
                        L^2/2^129)*2^129 +
                      (L^2/2^129*2^129+(2^129-1)) =
                      (H^2+2^129-1)/2^129*2^129 +
                      (2^129-1):=by
                    rw [← add_assoc,hsum]
                  rw [htmp]
                  have htmp2:=Nat.add_le_add_right hH' (2^129-1)
                  refine le_trans htmp2 ?_
                  have hpos2:0< (2:Nat)^129:=hpos
                  omega
          have htmp:((H^2+2^129-1)/2^129 -
                L^2/2^129)*2^129+L^2 ≤
              ((H-L)*(H+L)+2*2^129)+L^2:=by
            have heq:((H-L)*(H+L)+2*2^129)+L^2 =
                H^2+2*2^129:=by
              rw [h1]
              ring
            rw [heq]
            exact hkey
          exact Nat.le_of_add_le_add_right htmp
        have hHL:H+L≤ 2*2^129:=by omega
        have hbound:((H^2+2^129-1)/2^129 -
            L^2/2^129)*2^129 ≤
            (2*3^(i+1)-1)*2^129:=by
          have h1:(H-L)*(H+L)≤ (2*3^i-1)*(2*2^129) :=
            Nat.mul_le_mul hD hHL
          have h3succ:3^(i+1)=3*3^i:=by rw [pow_succ];ring
          calc ((H^2+2^129-1)/2^129-L^2/2^129)*2^129
             ≤ (H-L)*(H+L)+2*2^129:=hdiff
            _≤ (2*3^i-1)*(2*2^129)+2*2^129 :=
                Nat.add_le_add_right h1 _
            _=3^i*2^131:=by
                obtain ⟨d,hd⟩:∃ d,3^i=d+1 :=
                  ⟨3^i-1,by omega⟩
                rw [hd,show 2*(d+1)-1=2*d+1 by omega]
                ring
            _≤ (2*3^(i+1)-1)*2^129:=by
                rw [Nat.sub_mul,Nat.le_sub_iff_add_le (by
                  have h3pos':0< 3^(i+1) :=
                    Nat.pow_pos (show 0< 3 by norm_num)
                  have hle:1*(2:Nat)^129 ≤
                      (2*3^(i+1))*2^129 :=
                    Nat.mul_le_mul_right _ (by omega)
                  simpa using hle)]
                have hsmall:(2:Nat)^129≤ 3^i*2^130:=by
                  have h1:(1:Nat)*2^129≤ 3^i*2^130 :=
                    Nat.mul_le_mul h3pos
                      (Nat.pow_le_pow_right (by norm_num) (by norm_num))
                  simpa using h1
                nlinarith [h3succ,hsmall]
        exact Nat.le_of_mul_le_mul_right hbound (show 0< (2:Nat)^129 from Nat.pow_pos (by norm_num))
      · have hv:z148^(2^(i+1))/2^(2*g+1) =
            (z148^(2^i)/2^g)^2/2:=by
          have hden:(2:ℚ)^(2*g+1)=((2:ℚ)^g)^2*2:=by
            rw [pow_add,pow_one,← pow_mul]
            congr 1
            congr 1
            omega
          rw [pow_succ,pow_mul,hden,div_pow]
          ring
        rw [hv]
        have hfloor:((L^2/2^129:Nat):ℚ)/2^128 ≤
            ((L:ℚ)/2^128)^2/2:=by
          have h1:((L^2/2^129:Nat):ℚ)≤ (L:ℚ)^2/2^129:=by
            rw [le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
            have h:=Nat.div_mul_le_self (L^2) (2^129)
            have hq:(((L^2/2^129)*2^129:Nat):ℚ) ≤
                ((L^2:Nat):ℚ):=by exact_mod_cast h
            push_cast at hq
            nlinarith [hq]
          have h2:((L^2/2^129:Nat):ℚ)/2^128 ≤
              ((L:ℚ)^2/2^129)/2^128 :=
            div_le_div_of_nonneg_right h1 (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
          have h3:((L:ℚ)^2/2^129)/2^128 =
              ((L:ℚ)/2^128)^2/2:=by ring
          rwa [h3] at h2
        have hsq:((L:ℚ)/2^128)^2/2 ≤
            (z148^(2^i)/2^g)^2/2:=by
          apply div_le_div_of_nonneg_right _ (by norm_num:(0:ℚ)≤ 2)
          apply pow_le_pow_left₀ _ hlo
          exact div_nonneg (by exact_mod_cast Nat.zero_le L) (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
        exact le_trans hfloor hsq
      · have hv:z148^(2^(i+1))/2^(2*g+1) =
            (z148^(2^i)/2^g)^2/2:=by
          have hden:(2:ℚ)^(2*g+1)=((2:ℚ)^g)^2*2:=by
            rw [pow_add,pow_one,← pow_mul]
            congr 1
            congr 1
            omega
          rw [pow_succ,pow_mul,hden,div_pow]
          ring
        rw [hv]
        have hceil:((H:ℚ)/2^128)^2/2 ≤
            ((H^2+2^129-1)/2^129:Nat)/2^128:=by
          have h1:(H:ℚ)^2/2^129 ≤
              ((H^2+2^129-1)/2^129:Nat):=by
            rw [div_le_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
            have h2:H^2≤ ((H^2+2^129-1)/2^129)*2^129:=by
              have hdm:=Nat.div_add_mod (H^2+2^129-1) (2^129)
              have hmod:=Nat.mod_lt (H^2+2^129-1)
                (show 0< (2:Nat)^129 from Nat.pow_pos (by norm_num))
              rw [mul_comm] at hdm
              omega
            have hq:((H^2:Nat):ℚ) ≤
                ((((H^2+2^129-1)/2^129)*2^129:Nat):ℚ):=by
              exact_mod_cast h2
            rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hq
            exact hq
          have h2:((H:ℚ)^2/2^129)/2^128 ≤
              ((H^2+2^129-1)/2^129:Nat)/2^128 :=
            div_le_div_of_nonneg_right h1 (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
          have h3:((H:ℚ)^2/2^129)/2^128 =
              ((H:ℚ)/2^128)^2/2:=by ring
          rwa [h3] at h2
        have hsq:(z148^(2^i)/2^g)^2/2 ≤
            ((H:ℚ)/2^128)^2/2:=by
          apply div_le_div_of_nonneg_right _ (by norm_num:(0:ℚ)≤ 2)
          apply pow_le_pow_left₀ _ hhi
          apply div_nonneg _ (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
          apply pow_nonneg z130.le
        exact le_trans hsq hceil
    · have hb':H^2< 2^257:=by omega
      have hstep:z114 (i+1) =
          (2*g,L^2/2^128,(H^2+2^128-1)/2^128):=by
        have h1:z114 (i+1)=z112 (g,L,H):=by
          rw [show z114 (i+1)=z112 (z114 i) from rfl,
            hst]
        rw [h1]
        show (2*g+(if 2^257≤ H^2 then 1 else 0),
          L^2/2^(128+(if 2^257≤ H^2 then 1 else 0)),
          (H^2+2^(128+(if 2^257≤ H^2 then 1 else 0))-1) /
            2^(128+(if 2^257≤ H^2 then 1 else 0)))=_
        rw [if_neg hb]
        simp only [add_zero]
      rw [hstep]
      dsimp only
      have h3i:3^i≤ 3^44:=Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3pos:0< 3^i:=Nat.pow_pos (by norm_num)
      have hD:H-L≤ 2*3^i-1:=hwidth
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · have hlt:(H^2+2^128-1)/2^128< 2^129+1:=by
          rw [Nat.div_lt_iff_lt_mul
            (show 0< (2:Nat)^128 from Nat.pow_pos (by norm_num))]
          have hpow:(2^129+1)*(2:Nat)^128 =
              2^257+2^128:=by
            rw [add_mul,one_mul,← pow_add]
          rw [hpow]
          have hpos:0< (2:Nat)^128 :=
            Nat.pow_pos (show 0< 2 by norm_num)
          omega
        omega
      · apply Nat.div_le_div_right
        have h1:L^2≤ H^2:=Nat.pow_le_pow_left hLH 2
        have h2:H^2≤ H^2+2^128-1:=by
          have hpos:0< (2:Nat)^128 :=
            Nat.pow_pos (show 0< 2 by norm_num)
          omega
        exact le_trans h1 h2
      · rw [Nat.le_div_iff_mul_le (show 0< (2:Nat)^128 from Nat.pow_pos (by norm_num))]
        have hHle45:H≤ 46*2^123:=by
          by_contra hc
          push Not at hc
          have h1:(46*2^123)^2≤ H^2 :=
            Nat.pow_le_pow_left hc.le 2
          have h2:(46*2^123:Nat)^2=2116*2^246:=by
            rw [mul_pow,← pow_mul]
            norm_num
          have h3:(2:Nat)^257=2048*2^246:=by
            rw [show (2048:Nat)=2^11 from rfl,← pow_add]
          omega
        have hLge:2^128≤ L+2*3^i:=by
          have h1:2*3^i≤ 2^128:=by
            have h2:3^44≤ 2^70:=by decide
            omega
          omega
        have hsq:(2^128)^2≤ (L+2*3^i)^2 :=
          Nat.pow_le_pow_left hLge 2
        have hsqexp:(2^128)^2≤ L^2+2*L*(2*3^i) +
            (2*3^i)^2:=by
          have h1:=hsq
          ring_nf at h1 ⊢
          nlinarith [h1]
        have hLDprod:2*L*(2*3^i)≤ 184*3^i*2^123:=by
          have h1:2*L*(2*3^i)≤ (2*(46*2^123))*(2*3^i) :=
            Nat.mul_le_mul (by omega) le_rfl
          have h2:(2*(46*2^123):Nat)*(2*3^i) =
              184*3^i*2^123:=by ring
          rwa [h2] at h1
        have hD2:(2*3^i)^2≤ 3^i*2^123:=by
          have h1:4*3^i≤ 2^123:=by
            have h3:3^44≤ 2^70:=by decide
            nlinarith [h3i,h3]
          have h5:(2*3^i)^2=3^i*(4*3^i):=by ring
          exact h5 ▸ Nat.mul_le_mul_left (3^i) h1
        rw [Nat.sub_mul]
        have h3succ:3^(i+1)=3*3^i:=by rw [pow_succ];ring
        have hpow256:(2:Nat)^128*2^128=(2^128)^2:=by
          rw [← pow_add,← pow_mul]
        have hgoalcoef:2*3^(i+1)*2^128=192*3^i*2^123:=by
          rw [h3succ,show (2:Nat)^128=32*2^123 from by
            rw [show (32:Nat)=2^5 from rfl,← pow_add]]
          ring
        have hsub_le:2*3^(i+1)*2^128≤ 2^128*2^128:=by
          rw [hgoalcoef]
          have h128:(2:Nat)^128=32*2^123:=by
            rw [show (32:Nat)=2^5 from rfl,← pow_add]
          rw [h128]
          have h1:192*3^i≤ 1024*2^123:=by
            have h3:3^44≤ 2^70:=by decide
            have h4:(2:Nat)^70≤ 2^123 :=
              Nat.pow_le_pow_right (by norm_num) (by norm_num)
            nlinarith [h3i,h3,h4]
          calc 192*3^i*2^123≤ (1024*2^123)*2^123 :=
                Nat.mul_le_mul_right _ h1
            _=32*2^123*(32*2^123):=by ring
        omega
      · have hL'le:L^2/2^128≤ (H^2+2^128-1)/2^128 :=
          Nat.div_le_div_right (by
            have h1:L^2≤ H^2:=Nat.pow_le_pow_left hLH 2
            have h2:H^2≤ H^2+2^128-1:=by
              have hpos:0< (2:Nat)^128 :=
                Nat.pow_pos (show 0< 2 by norm_num)
              omega
            exact le_trans h1 h2)
        have hH':((H^2+2^128-1)/2^128)*2^128 ≤
            H^2+2^128-1 :=
          Nat.div_mul_le_self _ _
        have hL':L^2< (L^2/2^128+1)*2^128:=by
          have hdm:=Nat.div_add_mod (L^2) (2^128)
          have hmod:=Nat.mod_lt (L^2) (show 0< (2:Nat)^128 from Nat.pow_pos (by norm_num))
          nlinarith [hdm,hmod]
        have hdiff:((H^2+2^128-1)/2^128 -
            L^2/2^128)*2^128 ≤
            (H-L)*(H+L)+2*2^128:=by
          have h1:H^2=L^2+(H-L)*(H+L):=by
            obtain ⟨d,hd⟩:=Nat.le.dest hLH
            rw [← hd]
            have hd2:L+d-L=d:=by omega
            rw [hd2]
            ring
          have hsubmul:=Nat.sub_mul ((H^2+2^128-1)/2^128)
            (L^2/2^128) (2^128)
          have hmul_le:L^2/2^128*2^128 ≤
              (H^2+2^128-1)/2^128*2^128 :=
            Nat.mul_le_mul_right _ hL'le
          have hL'2:L^2≤ L^2/2^128*2^128+(2^128-1):=by
            have htmp:=hL'
            rw [add_mul,one_mul] at htmp
            have hpos:0< (2:Nat)^128 :=
              Nat.pow_pos (show 0< 2 by norm_num)
            omega
          have hkey:((H^2+2^128-1)/2^128 -
                L^2/2^128)*2^128+L^2 ≤
              H^2+2*2^128:=by
            have hsum:((H^2+2^128-1)/2^128 -
                  L^2/2^128)*2^128 +
                L^2/2^128*2^128 =
                (H^2+2^128-1)/2^128*2^128:=by
              rw [hsubmul]
              exact Nat.sub_add_cancel hmul_le
            have hpos:0< (2:Nat)^128 :=
              Nat.pow_pos (show 0< 2 by norm_num)
            calc ((H^2+2^128-1)/2^128 -
                    L^2/2^128)*2^128+L^2
               ≤ ((H^2+2^128-1)/2^128 -
                    L^2/2^128)*2^128 +
                  (L^2/2^128*2^128+(2^128-1)) :=
                  Nat.add_le_add_left hL'2 _
              _≤ H^2+2*2^128:=by
                  have htmp:((H^2+2^128-1)/2^128 -
                        L^2/2^128)*2^128 +
                      (L^2/2^128*2^128+(2^128-1)) =
                      (H^2+2^128-1)/2^128*2^128 +
                      (2^128-1):=by
                    rw [← add_assoc,hsum]
                  rw [htmp]
                  have htmp2:=Nat.add_le_add_right hH' (2^128-1)
                  refine le_trans htmp2 ?_
                  have hpos2:0< (2:Nat)^128:=hpos
                  omega
          have htmp:((H^2+2^128-1)/2^128 -
                L^2/2^128)*2^128+L^2 ≤
              ((H-L)*(H+L)+2*2^128)+L^2:=by
            have heq:((H-L)*(H+L)+2*2^128)+L^2 =
                H^2+2*2^128:=by
              rw [h1]
              ring
            rw [heq]
            exact hkey
          exact Nat.le_of_add_le_add_right htmp
        have hHle:H≤ 46*2^123:=by
          by_contra hc
          push Not at hc
          have h1:(46*2^123)^2≤ H^2 :=
            Nat.pow_le_pow_left hc.le 2
          have h2:(46*2^123:Nat)^2=2116*2^246:=by
            rw [mul_pow,← pow_mul]
            norm_num
          have h3:(2:Nat)^257=2048*2^246:=by
            rw [show (2048:Nat)=2^11 from rfl,← pow_add]
          omega
        have hHL:H+L≤ 92*2^123:=by omega
        have hbound:((H^2+2^128-1)/2^128 -
            L^2/2^128)*2^128 ≤
            (2*3^(i+1)-1)*2^128:=by
          have h1:(H-L)*(H+L)≤ (2*3^i-1)*(92*2^123) :=
            Nat.mul_le_mul hD hHL
          have h3succ:3^(i+1)=3*3^i:=by rw [pow_succ];ring
          calc ((H^2+2^128-1)/2^128-L^2/2^128)*2^128
             ≤ (H-L)*(H+L)+2*2^128:=hdiff
            _≤ (2*3^i-1)*(92*2^123)+2*2^128 :=
                Nat.add_le_add_right h1 _
            _=184*3^i*2^123-28*2^123:=by
                obtain ⟨d,hd⟩:∃ d,3^i=d+1 :=
                  ⟨3^i-1,by omega⟩
                rw [hd,show 2*(d+1)-1=2*d+1 by omega]
                have h128:(2:Nat)^128=32*2^123:=by
                  rw [show (32:Nat)=2^5 from rfl,← pow_add]
                rw [h128]
                ring_nf
                omega
            _≤ (2*3^(i+1)-1)*2^128:=by
                rw [Nat.sub_mul,Nat.le_sub_iff_add_le (by
                  have h3pos':0< 3^(i+1) :=
                    Nat.pow_pos (show 0< 3 by norm_num)
                  have hle:1*(2:Nat)^128 ≤
                      (2*3^(i+1))*2^128 :=
                    Nat.mul_le_mul_right _ (by omega)
                  simpa using hle)]
                have h128:(2:Nat)^128=32*2^123:=by
                  rw [show (32:Nat)=2^5 from rfl,← pow_add]
                have hsmall:28*2^123≤ 184*3^i*2^123:=by
                  have h1:28*2^123≤ (184*3^i)*2^123 :=
                    Nat.mul_le_mul_right _ (by nlinarith [h3pos])
                  have heq2:(184*3^i)*(2:Nat)^123 =
                      184*3^i*2^123:=by ring
                  rwa [heq2] at h1
                have heq:2*3^(i+1)*2^128 =
                    192*3^i*2^123:=by
                  rw [h3succ,h128]
                  ring
                omega
        exact Nat.le_of_mul_le_mul_right hbound (show 0< (2:Nat)^128 from Nat.pow_pos (by norm_num))
      · have hv:z148^(2^(i+1))/2^(2*g) =
            (z148^(2^i)/2^g)^2:=by
          have hden:(2:ℚ)^(2*g)=((2:ℚ)^g)^2:=by
            rw [← pow_mul]
            congr 1
            omega
          rw [pow_succ,pow_mul,hden,div_pow]
        rw [hv]
        have hfloor:((L^2/2^128:Nat):ℚ)/2^128 ≤
            ((L:ℚ)/2^128)^2:=by
          have h1:((L^2/2^128:Nat):ℚ)≤ (L:ℚ)^2/2^128:=by
            rw [le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
            have h:=Nat.div_mul_le_self (L^2) (2^128)
            have hq:(((L^2/2^128)*2^128:Nat):ℚ) ≤
                ((L^2:Nat):ℚ):=by exact_mod_cast h
            push_cast at hq
            nlinarith [hq]
          have h2:((L^2/2^128:Nat):ℚ)/2^128 ≤
              ((L:ℚ)^2/2^128)/2^128 :=
            div_le_div_of_nonneg_right h1 (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
          have h3:((L:ℚ)^2/2^128)/2^128 =
              ((L:ℚ)/2^128)^2:=by ring
          rwa [h3] at h2
        have hsq:((L:ℚ)/2^128)^2 ≤
            (z148^(2^i)/2^g)^2 :=
          pow_le_pow_left₀
            (div_nonneg (by exact_mod_cast Nat.zero_le L) (by norm_num)) hlo 2
        exact le_trans hfloor hsq
      · have hv:z148^(2^(i+1))/2^(2*g) =
            (z148^(2^i)/2^g)^2:=by
          have hden:(2:ℚ)^(2*g)=((2:ℚ)^g)^2:=by
            rw [← pow_mul]
            congr 1
            omega
          rw [pow_succ,pow_mul,hden,div_pow]
        rw [hv]
        have hceil:((H:ℚ)/2^128)^2 ≤
            ((H^2+2^128-1)/2^128:Nat)/2^128:=by
          have h1:(H:ℚ)^2/2^128 ≤
              ((H^2+2^128-1)/2^128:Nat):=by
            rw [div_le_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
            have h2:H^2≤ ((H^2+2^128-1)/2^128)*2^128:=by
              have hdm:=Nat.div_add_mod (H^2+2^128-1) (2^128)
              have hmod:=Nat.mod_lt (H^2+2^128-1)
                (show 0< (2:Nat)^128 from Nat.pow_pos (by norm_num))
              rw [mul_comm] at hdm
              omega
            have hq:((H^2:Nat):ℚ) ≤
                ((((H^2+2^128-1)/2^128)*2^128:Nat):ℚ):=by
              exact_mod_cast h2
            rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hq
            exact hq
          have h2:((H:ℚ)^2/2^128)/2^128 ≤
              ((H^2+2^128-1)/2^128:Nat)/2^128 :=
            div_le_div_of_nonneg_right h1 (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
          have h3:((H:ℚ)^2/2^128)/2^128 =
              ((H:ℚ)/2^128)^2:=by ring
          rwa [h3] at h2
        have hsq:(z148^(2^i)/2^g)^2 ≤
            ((H:ℚ)/2^128)^2 :=
          pow_le_pow_left₀
            (div_nonneg (pow_nonneg z130.le _) (by norm_num)) hhi 2
        exact le_trans hsq hceil
theorem z103:(z114 44).1=2537889064:=by decide
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
theorem z48 :
    (2:ℚ)^2537889064*(1-2*3^44/2^128) ≤
      z148^(2^44) ∧
    z148^(2^44)≤ (2:ℚ)^(2537889064+1):=by
  obtain ⟨hH,hLH,hLlo,hwidth,hlo,hhi⟩:=z102 (i:=44) le_rfl
  rw [z103] at hlo hhi
  constructor
  · have h1:(2:ℚ)^2537889064*(1-2*3^44/2^128) ≤
        ((z114 44).2.1:ℚ)/2^128*2^2537889064:=by
      rw [mul_comm ((2:ℚ)^2537889064) _]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
      have hLq:((2^128-2*3^44:Nat):ℚ) ≤
          ((z114 44).2.1:ℚ):=by exact_mod_cast hLlo
      have hsub:((2^128-2*3^44:Nat):ℚ) =
          (2:ℚ)^128-2*3^44:=by
        have hle:2*3^44≤ 2^128:=by decide
        rw [Nat.cast_sub hle]
        push_cast
        ring
      rw [hsub] at hLq
      rw [le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
      nlinarith [hLq]
    have h2:((z114 44).2.1:ℚ)/2^128*2^2537889064 ≤
        z148^(2^44):=by
      have h3:((z114 44).2.1:ℚ)/2^128*2^2537889064 ≤
          z148^(2^44)/2^2537889064*2^2537889064 :=
        mul_le_mul_of_nonneg_right hlo
          (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
      have h4:z148^(2^44)/2^2537889064*2^2537889064 =
          z148^(2^44) :=
        div_mul_cancel₀ _ (pow_ne_zero _ (show (2:ℚ)≠ 0 by norm_num))
      rwa [h4] at h3
    exact le_trans h1 h2
  · have h2:z148^(2^44) ≤
        ((z114 44).2.2:ℚ)/2^128*2^2537889064:=by
      have h3:z148^(2^44)/2^2537889064*2^2537889064 ≤
          ((z114 44).2.2:ℚ)/2^128*2^2537889064 :=
        mul_le_mul_of_nonneg_right hhi
          (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
      have h4:z148^(2^44)/2^2537889064*2^2537889064 =
          z148^(2^44) :=
        div_mul_cancel₀ _ (pow_ne_zero _ (show (2:ℚ)≠ 0 by norm_num))
      rwa [h4] at h3
    have h1:((z114 44).2.2:ℚ)/2^128*2^2537889064 ≤
        (2:ℚ)^(2537889064+1):=by
      have hHq:((z114 44).2.2:ℚ)≤ (2:ℚ)^129:=by
        have hq:(((z114 44).2.2:Nat):ℚ) ≤
            ((2^129:Nat):ℚ):=by
          exact_mod_cast hH
        rw [Nat.cast_pow] at hq
        exact hq
      have h3:((z114 44).2.2:ℚ)/2^128≤ 2:=by
        calc ((z114 44).2.2:ℚ)/2^128
           ≤ (2:ℚ)^129/2^128 :=
              div_le_div_of_nonneg_right hHq
                (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
          _=2:=by
              rw [show (2:ℚ)^129=2*2^128 from by rw [pow_succ'],
                mul_comm (2:ℚ) (2^128)]
              exact mul_div_cancel_left₀ 2
                (pow_ne_zero _ (show (2:ℚ)≠ 0 by norm_num))
      have h4:((z114 44).2.2:ℚ)/2^128*2^2537889064 ≤
          2*2^2537889064 :=
        mul_le_mul_of_nonneg_right h3
          (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
      have h5:(2:ℚ)*2^2537889064=2^(2537889064+1):=by
        conv_rhs=>rw [pow_succ]
        rw [mul_comm]
      rwa [h5] at h4
    exact le_trans h2 h1
theorem z84 {s:Int} (hs : -500000≤ s) :
    z140 s*z148^500000=z148^(s+500000).toNat:=by
  by_cases hs0:0≤ s
  · have h1:z140 s=z148^s.toNat:=by simp [z140,hs0]
    rw [h1,← pow_add]
    congr 1
    omega
  · push Not at hs0
    have h1:z140 s=z143^(-s).toNat:=by
      simp [z140,show ¬ (0:Int)≤ s by omega]
    have hBi:z143=(z148)⁻¹:=by
      rw [z143,z148]
      norm_num
    rw [h1,hBi,inv_pow]
    have hsum:500000=(-s).toNat+(s+500000).toNat:=by omega
    conv_lhs=>rw [hsum,pow_add]
    rw [← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt z130)),
      one_mul]
theorem z104:(1+1/(2:ℚ)^23)^(2^44)≤ 2^(2^22):=by
  have h1:(1+1/(2:ℚ)^23)^(2^22)≤ 2:=by
    refine le_trans (z33 (by norm_num) (2^22) (by norm_num)) ?_
    norm_num
  calc (1+1/(2:ℚ)^23)^(2^44)
     =((1+1/(2:ℚ)^23)^(2^22))^(2^22):=by
        rw [← pow_mul]
        congr 1
    _≤ (2:ℚ)^(2^22) :=
        pow_le_pow_left₀ (by norm_num) h1 _
theorem z85 (n:Nat) :
    (z148^(2^44))^n≤ (2:ℚ)^((2537889064+1)*n):=by
  have h:(z148^(2^44))^n≤ ((2:ℚ)^(2537889064+1))^n :=
    pow_le_pow_left₀ (pow_nonneg z130.le _) z48.2 n
  have heq:((2:ℚ)^(2537889064+1))^n =
      (2:ℚ)^((2537889064+1)*n):=by rw [← pow_mul]
  rwa [heq] at h
theorem z86 {n:Nat} (hn:n≤ 1000000) :
    (2:ℚ)^(2537889064*n)/2≤ (z148^(2^44))^n:=by
  set eps:ℚ:=2*3^44/2^128 with hepsdef
  have heps_nonneg:0≤ eps:=by
    rw [hepsdef]
    exact div_nonneg (by norm_num) (pow_nonneg (by norm_num) _)
  have heps_small:eps≤ 1/2000000:=by
    rw [hepsdef]
    norm_num
  have hbern:(1:ℚ)/2≤ (1-eps)^n:=by
    have h1:=z34 heps_nonneg
      (le_trans heps_small (by norm_num)) n
    have h2:(n:ℚ)*eps≤ 1/2:=by
      have hnq:(n:ℚ)≤ 1000000:=by exact_mod_cast hn
      have h3:=mul_le_mul hnq heps_small heps_nonneg (by norm_num)
      norm_num at h3 ⊢
      linarith [h3]
    have h3:=sub_le_sub_left h2 (1:ℚ)
    refine le_trans ?_ (le_trans h3 h1)
    norm_num
  have hraise:((2:ℚ)^2537889064*(1-eps))^n ≤
        (z148^(2^44))^n :=
    pow_le_pow_left₀
      (mul_nonneg (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _)
        (sub_nonneg.mpr (le_trans heps_small (by norm_num))))
      z48.1 n
  rw [mul_pow,← pow_mul] at hraise
  refine le_trans ?_ hraise
  have h1:(2:ℚ)^(2537889064*n)/2 =
      (2:ℚ)^(2537889064*n)*(1/2):=by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_left hbern (pow_nonneg (by norm_num) _)
theorem z87 {m G:Nat} {s:Int} (hm32:32≤ m) (hm95:m≤ 95)
    (hG:G< 16384)
    (hs:s*2^64≤ (((m:Int)-64)*2^32+G*2^18) *
      59543866431248-184467440737095516) :
    s*(2537889064+1)+500000+2^22+1 ≤
      ((m:Int)-64)*2^45+G*2^31:=by
  set L:Int:=((m:Int)-64)*2^32+G*2^18 with hLdef
  have hLbound:|L|≤ 137438953472:=by
    rw [hLdef,abs_le]
    constructor<;>omega
  have hmul:=mul_le_mul_of_nonneg_left hs
    (show (0:Int)≤ 2537889064+1 by norm_num)
  have hK:(2537889064+1:Int)*59543866431248 =
      2^77+51856226664848:=by norm_num
  have hint:51856226664848*L≤ 51856226664848*137438953472 :=
    mul_le_mul_of_nonneg_left (abs_le.mp hLbound).2 (by norm_num)
  have hnum:51856226664848*137438953472 +
      2^64*(500000+2^22+1) ≤
      (2537889064+1)*184467440737095516:=by norm_num
  have hgoal2:(2:Int)^64 *
        (s*(2537889064+1)+500000+2^22+1) ≤
      2^64*(((m:Int)-64)*2^45+G*2^31):=by
    have hR:(2:Int)^64*(((m:Int)-64)*2^45+G*2^31) =
        2^77*L:=by
      rw [hLdef]
      ring
    rw [hR]
    nlinarith [hmul,hK,hint,hnum]
  exact le_of_mul_le_mul_left hgoal2 (pow_pos (by norm_num:(0:Int)< 2) 64)
theorem z88 {m G:Nat} {s:Int} (hm32:32≤ m) (hm95:m≤ 95)
    (hG:G< 16384)
    (hs:(((m:Int)-64)*2^32+G*2^18)*59543866431248 +
      15793534762490258745< s*2^64) :
    ((m:Int)-64)*2^45+G*2^31+2^31+500000+2^22+2 ≤
      s*2537889064:=by
  set L:Int:=((m:Int)-64)*2^32+G*2^18 with hLdef
  have hLbound:|L|≤ 137438953472:=by
    rw [hLdef,abs_le]
    constructor<;>omega
  have hmul:=mul_lt_mul_of_pos_left hs
    (show (0:Int)< 2537889064 by norm_num)
  have hK:(2537889064:Int)*59543866431248 =
      2^77-7687639766400:=by norm_num
  have hint : -7687639766400*L≤ 7687639766400*137438953472:=by
    have h1 : -L≤ 137438953472:=by
      have:=(abs_le.mp hLbound).1
      omega
    have h2:=mul_le_mul_of_nonneg_left h1
      (show (0:Int)≤ 7687639766400 by norm_num)
    nlinarith [h2]
  have hnum:2^64*(2^31+500000+2^22+2) +
      7687639766400*137438953472 ≤
      2537889064*(15793534762490258745+1):=by norm_num
  have hgoal2:(2:Int)^64 *
        (((m:Int)-64)*2^45+G*2^31+2^31+500000 +
          2^22+2) ≤
      2^64*(s*2537889064):=by
    have hL2:(2:Int)^64 *
          (((m:Int)-64)*2^45+G*2^31+2^31+500000 +
            2^22+2) =
        2^77*L+2^64*(2^31+500000+2^22+2):=by
      rw [hLdef]
      ring
    rw [hL2]
    nlinarith [hmul,hK,hint,hnum]
  exact le_of_mul_le_mul_left hgoal2 (pow_pos (by norm_num:(0:Int)< 2) 64)
set_option maxHeartbeats 800000 in
theorem z89 {p m G:Nat} {s:Int} (hm32:32≤ m) (hm95:m≤ 95)
    (hG:G< 16384)
    (hloop:(2:ℚ)^G≤ ((p:ℚ)/2^m)^16384)
    (hs_bound:s*2^64≤ (((m:Int)-64)*2^32+G*2^18) *
      59543866431248-184467440737095516)
    (hs_ge : -443637≤ s) :
    (2:ℚ)^128*z140 s*(1+1/2^23)≤ (p:ℚ)^2:=by
  set S:Nat:=(s+500000).toNat with hSdef
  have hS:(S:Int)=s+500000:=Int.toNat_of_nonneg (by omega)
  have hshift:z140 s*z148^500000=z148^S :=
    z84 (by omega)
  suffices hmul:((2:ℚ)^128*z140 s*(1+1/2^23)) *
        z148^500000≤ (p:ℚ)^2*z148^500000 from
    le_of_mul_le_mul_right hmul (pow_pos z130 _)
  have hLHS:((2:ℚ)^128*z140 s*(1+1/2^23)) *
        z148^500000 =
      (2:ℚ)^128*z148^S*(1+1/2^23):=by
    have h1:((2:ℚ)^128*z140 s*(1+1/2^23)) *
          z148^500000 =
        (2:ℚ)^128*(z140 s*z148^500000)*(1+1/2^23):=by
      ring
    rw [h1,hshift]
  rw [hLHS]
  apply z18
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _)
      (pow_nonneg z130.le _)) (by norm_num))
    (mul_nonneg (pow_nonneg (by exact_mod_cast Nat.zero_le p) _)
      (pow_nonneg z130.le _))
    (n:=2^44) (by norm_num)
  have hLraise:((2:ℚ)^128*z148^S*(1+1/2^23))^(2^44) ≤
      (2:ℚ)^(128*2^44+S*(2537889064+1)+2^22):=by
    calc ((2:ℚ)^128*z148^S*(1+1/2^23))^(2^44)
       =((2:ℚ)^128)^(2^44)*(z148^S)^(2^44) *
            (1+1/2^23)^(2^44):=by
          rw [mul_pow,mul_pow]
      _≤ (2:ℚ)^(128*2^44)*(2:ℚ)^((2537889064+1)*S) *
            (2:ℚ)^(2^22):=by
          apply mul_le_mul _ z104 (pow_nonneg (by norm_num:(0:ℚ)≤ 1+1/2^23) _)
            (mul_nonneg (pow_nonneg (by norm_num) _)
              (pow_nonneg (by norm_num) _))
          apply mul_le_mul _ _ (pow_nonneg (pow_nonneg z130.le _) _)
            (pow_nonneg (by norm_num) _)
          · rw [← pow_mul]
          · have heq:(z148^S)^(2^44)=(z148^(2^44))^S:=by
              rw [← pow_mul,mul_comm S (2^44),pow_mul]
            rw [heq]
            exact z85 S
      _=(2:ℚ)^(128*2^44+S*(2537889064+1)+2^22):=by
          rw [← pow_add,← pow_add]
          congr 1
          ring
  have hp_pow:(2:ℚ)^(m*2^45+G*2^31)≤ (p:ℚ)^(2^45):=by
    calc (2:ℚ)^(m*2^45+G*2^31)
       =((2:ℚ)^m)^(2^45)*((2:ℚ)^G)^(2^31):=by
          rw [← pow_mul,← pow_mul,← pow_add]
      _≤ ((2:ℚ)^m)^(2^45) *
            (((p:ℚ)/2^m)^16384)^(2^31) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (pow_nonneg (by norm_num) _) hloop _)
            (pow_nonneg (pow_nonneg (by norm_num) _) _)
      _=((2:ℚ)^m)^(2^45)*((p:ℚ)/2^m)^(2^45):=by
          have hmant:(((p:ℚ)/2^m)^16384)^(2^31) =
              ((p:ℚ)/2^m)^(2^45):=by
            rw [← pow_mul,show 16384*2^31=2^45 from by norm_num]
          rw [hmant]
      _=((2:ℚ)^m*((p:ℚ)/2^m))^(2^45):=by
          rw [mul_pow]
      _=(p:ℚ)^(2^45):=by
          rw [mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num:(2:ℚ)≠ 0))]
  have hRraise:(2:ℚ)^(m*2^45+G*2^31 +
        2537889064*500000)/2 ≤
      ((p:ℚ)^2*z148^500000)^(2^44):=by
    have heq:((p:ℚ)^2*z148^500000)^(2^44) =
        (p:ℚ)^(2^45)*(z148^(2^44))^500000:=by
      rw [mul_pow,← pow_mul,show 2*2^44=2^45 from by norm_num,
        ← pow_mul,mul_comm 500000 (2^44),pow_mul]
    rw [heq]
    have hprod:=mul_le_mul hp_pow (z86 (n:=500000) (by norm_num))
      (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
      (pow_nonneg (by exact_mod_cast Nat.zero_le p) _)
    have hLHS2:(2:ℚ)^(m*2^45+G*2^31) *
          ((2:ℚ)^(2537889064*500000)/2) =
        (2:ℚ)^(m*2^45+G*2^31+2537889064*500000)/2:=by
      rw [← mul_div_assoc,← pow_add]
    rwa [hLHS2] at hprod
  have hexpNat:128*2^44+S*(2537889064+1)+2^22+1 ≤
      m*2^45+G*2^31+2537889064*500000:=by
    have hexp:=z87 hm32 hm95 hG hs_bound
    have hInt:((128*2^44+S*(2537889064+1)+2^22+1:Nat) :
          Int) ≤
        ((m*2^45+G*2^31+2537889064*500000:Nat):Int):=by
      push_cast
      rw [hS]
      have heq:(s+500000)*(2537889064+1:Int) =
          s*(2537889064+1)+500000*(2537889064+1):=by ring
      omega
    exact_mod_cast hInt
  refine le_trans hLraise (le_trans ?_ hRraise)
  calc (2:ℚ)^(128*2^44+S*(2537889064+1)+2^22)
     =(2:ℚ)^(128*2^44+S*(2537889064+1)+2^22+1)/2:=by
        conv_rhs=>rw [pow_succ]
        exact (mul_div_cancel_right₀ _ (by norm_num:(2:ℚ)≠ 0)).symm
    _≤ (2:ℚ)^(m*2^45+G*2^31+2537889064*500000)/2 :=
        div_le_div_of_nonneg_right (z54 hexpNat) (by norm_num)
set_option maxHeartbeats 800000 in
theorem z90 {p m G:Nat} {s:Int} (hm32:32≤ m) (hm95:m≤ 95)
    (hG:G< 16384)
    (hloop:((p:ℚ)/2^m)^16384 ≤
      (2:ℚ)^(G+1)*(1+1/2^38))
    (hs_bound:(((m:Int)-64)*2^32+G*2^18)*59543866431248 +
      15793534762490258745< s*2^64)
    (hs_ge : -443637≤ s) (hs_le:s≤ 443637) :
    (p:ℚ)^2*(1+1/2^23)≤ (2:ℚ)^128*z140 s:=by
  set S:Nat:=(s+500000).toNat with hSdef
  have hS:(S:Int)=s+500000:=Int.toNat_of_nonneg (by omega)
  have hSle:S≤ 1000000:=by omega
  have hshift:z140 s*z148^500000=z148^S :=
    z84 (by omega)
  suffices hmul:((p:ℚ)^2*(1+1/2^23))*z148^500000 ≤
        ((2:ℚ)^128*z140 s)*z148^500000 from
    le_of_mul_le_mul_right hmul (pow_pos z130 _)
  have hRHS:((2:ℚ)^128*z140 s)*z148^500000 =
      (2:ℚ)^128*z148^S:=by
    have h1:((2:ℚ)^128*z140 s)*z148^500000 =
        (2:ℚ)^128*(z140 s*z148^500000):=by ring
    rw [h1,hshift]
  rw [hRHS]
  apply z18
    (mul_nonneg (mul_nonneg (pow_nonneg (by exact_mod_cast Nat.zero_le p) _)
      (by norm_num)) (pow_nonneg z130.le _))
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg z130.le _))
    (n:=2^44) (by norm_num)
  have hfactor38:(1+1/(2:ℚ)^38)^(2^31)≤ 2:=by
    refine le_trans (z33 (by norm_num) (2^31) (by norm_num)) ?_
    norm_num
  have hp_pow:(p:ℚ)^(2^45) ≤
      (2:ℚ)^(m*2^45+(G+1)*2^31)*2:=by
    calc (p:ℚ)^(2^45)
       =((2:ℚ)^m)^(2^45)*((p:ℚ)/2^m)^(2^45):=by
          rw [← mul_pow,mul_div_cancel₀ _
            (pow_ne_zero _ (by norm_num:(2:ℚ)≠ 0))]
      _=((2:ℚ)^m)^(2^45) *
            (((p:ℚ)/2^m)^16384)^(2^31):=by
          have hmant:((p:ℚ)/2^m)^(2^45) =
              (((p:ℚ)/2^m)^16384)^(2^31):=by
            rw [← pow_mul,show 16384*2^31=2^45 from by norm_num]
          rw [hmant]
      _≤ ((2:ℚ)^m)^(2^45) *
            ((2:ℚ)^(G+1)*(1+1/2^38))^(2^31) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀
              (pow_nonneg (div_nonneg (by exact_mod_cast Nat.zero_le p)
                (pow_nonneg (by norm_num) _)) _) hloop _)
            (pow_nonneg (pow_nonneg (by norm_num) _) _)
      _=((2:ℚ)^m)^(2^45)*(((2:ℚ)^(G+1))^(2^31) *
            (1+1/2^38)^(2^31)):=by
          rw [mul_pow]
      _≤ ((2:ℚ)^m)^(2^45)*(((2:ℚ)^(G+1))^(2^31)*2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hfactor38
              (pow_nonneg (pow_nonneg (by norm_num) _) _))
            (pow_nonneg (pow_nonneg (by norm_num) _) _)
      _=(2:ℚ)^(m*2^45+(G+1)*2^31)*2:=by
          rw [← pow_mul,← pow_mul,← mul_assoc,← pow_add]
  have hLraise:(((p:ℚ)^2*(1+1/2^23)) *
        z148^500000)^(2^44) ≤
      (2:ℚ)^(m*2^45+(G+1)*2^31+1+2^22 +
        (2537889064+1)*500000):=by
    calc (((p:ℚ)^2*(1+1/2^23))*z148^500000)^(2^44)
       =((p:ℚ)^2)^(2^44)*(1+1/2^23)^(2^44) *
            (z148^500000)^(2^44):=by
          rw [mul_pow,mul_pow]
      _=(p:ℚ)^(2^45)*(1+1/2^23)^(2^44) *
            (z148^(2^44))^500000:=by
          rw [← pow_mul,show 2*2^44=2^45 from by norm_num,
            ← pow_mul,mul_comm 500000 (2^44),pow_mul]
      _≤ ((2:ℚ)^(m*2^45+(G+1)*2^31)*2) *
            (2:ℚ)^(2^22)*(2:ℚ)^((2537889064+1)*500000):=by
          apply mul_le_mul _ (z85 500000)
            (pow_nonneg (pow_nonneg z130.le _) _)
            (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
              (pow_nonneg (by norm_num) _))
          apply mul_le_mul hp_pow z104 (pow_nonneg (by norm_num:(0:ℚ)≤ 1+1/2^23) _)
            (mul_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
      _=(2:ℚ)^(m*2^45+(G+1)*2^31+1+2^22 +
            (2537889064+1)*500000):=by
          rw [mul_assoc ((2:ℚ)^(m*2^45+(G+1)*2^31)) 2
            ((2:ℚ)^(2^22)),← pow_succ',← pow_add,← pow_add]
          have hexp:m*2^45+(G+1)*2^31+(2^22+1) +
                (2537889064+1)*500000 =
              m*2^45+(G+1)*2^31+1+2^22 +
                (2537889064+1)*500000:=by ring
          rw [hexp]
  have hRraise:(2:ℚ)^(128*2^44+S*2537889064)/2 ≤
      ((2:ℚ)^128*z148^S)^(2^44):=by
    have heq:((2:ℚ)^128*z148^S)^(2^44) =
        (2:ℚ)^(128*2^44)*(z148^(2^44))^S:=by
      rw [mul_pow,← pow_mul,← pow_mul,mul_comm S (2^44),pow_mul z148 (2^44) S]
    rw [heq]
    have hprod:=mul_le_mul (le_refl ((2:ℚ)^(128*2^44)))
      (z86 hSle)
      (div_nonneg (pow_nonneg (by norm_num) _) (by norm_num))
      (pow_nonneg (by norm_num) _)
    have hLHS2:(2:ℚ)^(128*2^44) *
          ((2:ℚ)^(2537889064*S)/2) =
        (2:ℚ)^(128*2^44+S*2537889064)/2:=by
      rw [mul_comm 2537889064 S,← mul_div_assoc,← pow_add]
    rwa [hLHS2] at hprod
  have hexpNat:m*2^45+(G+1)*2^31+1+2^22 +
        (2537889064+1)*500000+1 ≤
      128*2^44+S*2537889064:=by
    have hexp:=z88 hm32 hm95 hG hs_bound
    have hInt:((m*2^45+(G+1)*2^31+1+2^22 +
          (2537889064+1)*500000+1:Nat):Int) ≤
        ((128*2^44+S*2537889064:Nat):Int):=by
      push_cast
      rw [hS]
      have heq:(s+500000)*(2537889064:Int) =
          s*2537889064+500000*2537889064:=by ring
      omega
    exact_mod_cast hInt
  refine le_trans hLraise (le_trans ?_ hRraise)
  calc (2:ℚ)^(m*2^45+(G+1)*2^31+1+2^22 +
        (2537889064+1)*500000)
     =(2:ℚ)^(m*2^45+(G+1)*2^31+1+2^22 +
          (2537889064+1)*500000+1)/2:=by
        conv_rhs=>rw [pow_succ]
        exact (mul_div_cancel_right₀ _ (by norm_num:(2:ℚ)≠ 0)).symm
    _≤ (2:ℚ)^(128*2^44+S*2537889064)/2 :=
        div_le_div_of_nonneg_right (z54 hexpNat) (by norm_num)
set_option maxHeartbeats 800000 in
theorem z91 {r0:U128} {u0:ℚ}
    (hr0lo:2^63≤ r0.val) (hr0hi:r0.val< 2^64)
    (hu0:u0=(r0.val:ℚ)/2^63) :
    tick_math.tick_index_from_sqrt_price_loop
      9223372036854775808#i128 0#u32 0#i128 r0
     ⦃acc=>∃ G:Nat,G< 16384∧acc.val=G*2^50 ∧
        (2:ℚ)^G≤ u0^16384 ∧
        u0^16384≤ (2:ℚ)^(G+1)*(1+3^14/2^62)⦄:=by
  unfold tick_math.tick_index_from_sqrt_price_loop
  apply loop.spec_decr_nat
    (measure:=fun p:I128 × U32 × I128 × U128 =>
      14-p.2.1.val)
    (inv:=fun p:I128 × U32 × I128 × U128 =>
      ∃ i G:Nat,i≤ 14∧p.2.1.val=i∧p.1.val=2^(63-i) ∧
        G< 2^i∧p.2.2.1.val=G*2^(64-i) ∧
        2^63≤ p.2.2.2.val∧p.2.2.2.val< 2^64 ∧
        (2:ℚ)^G*((p.2.2.2.val:ℚ)/2^63)≤ u0^(2^i) ∧
        u0^(2^i)≤ (2:ℚ)^G*((p.2.2.2.val:ℚ)/2^63) *
          (1+3^i/2^62))
    (post:=fun acc:I128=>∃ G:Nat,G< 16384 ∧
      acc.val=G*2^50 ∧
      (2:ℚ)^G≤ u0^16384 ∧
      u0^16384≤ (2:ℚ)^(G+1)*(1+3^14/2^62))
  · rintro ⟨bit,prec,acc,r⟩
      ⟨j,G,hi14,hprec,hbit,hG,hacc,hrlo,hrhi,hsandlo,hsandhi⟩
    simp only [] at hprec hbit hacc hrlo hrhi hsandlo hsandhi
    unfold tick_math.tick_index_from_sqrt_price_loop.body
    simp only [tick_math.BIT_PRECISION]
    by_cases hi:j< 14
    · have hbitpos:0< bit.val:=by
        rw [hbit]
        exact pow_pos (by norm_num) _
      have hbitbound:bit.val≤ 2^63:=by
        rw [hbit]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have haccbound:0≤ acc.val∧acc.val< 2^64:=by
        rw [hacc]
        constructor
        · exact mul_nonneg (by exact_mod_cast Nat.zero_le G)
            (pow_nonneg (by norm_num) _)
        · have h1:(G:Int)*2^(64-j)< 2^j*2^(64-j):=by
            apply Int.mul_lt_mul_of_pos_right _ (pow_pos (by norm_num) _)
            exact_mod_cast hG
          have h2:(2:Int)^j*2^(64-j)=2^64:=by
            rw [← pow_add]
            congr 1
            omega
          omega
      have hr2lt:r.val^2< 2^128:=by
        have h1:r.val^2< (2^64)^2 :=
          Nat.pow_lt_pow_left hrhi (by norm_num)
        have h2:((2:Nat)^64)^2=2^128:=by
          rw [← pow_mul]
        omega
      step*
      ·
        have hb_le:is_r_more_than_two.val≤ 1:=by
          rw [is_r_more_than_two_post,Nat.shiftRight_eq_div_pow]
          have hlt:r1.val/2^127< 2:=by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0< 2 by norm_num))]
            have hpow:(2:Nat)*2^127=2^128:=by
              rw [← pow_succ']
            rw [hpow,r1_post]
            have hsq:r.val*r.val=r.val^2:=by ring
            omega
          omega
        have hi1val:i1.val=is_r_more_than_two.val:=by
          rw [i1_post,UScalar.hcast_val_eq]
          exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega) (by omega)
        have hprod:0≤ bit.val*i1.val :=
          mul_nonneg hbitpos.le (by omega)
        rw [I128.min_eq]
        have hpos:(0:Int)≤ 2^127:=pow_nonneg (by norm_num) _
        omega
      ·
        have hb_le:is_r_more_than_two.val≤ 1:=by
          rw [is_r_more_than_two_post,Nat.shiftRight_eq_div_pow]
          have hlt:r1.val/2^127< 2:=by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0< 2 by norm_num))]
            have hpow:(2:Nat)*2^127=2^128:=by
              rw [← pow_succ']
            rw [hpow,r1_post]
            have hsq:r.val*r.val=r.val^2:=by ring
            omega
          omega
        have hi1val:i1.val=is_r_more_than_two.val:=by
          rw [i1_post,UScalar.hcast_val_eq]
          exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega) (by omega)
        calc bit.val*i1.val≤ 2^63*1 :=
              mul_le_mul hbitbound (by omega) (by omega)
                (pow_nonneg (by norm_num) _)
          _≤ I128.max:=by
              rw [I128.max_eq]
              norm_num
      ·
        have hb_le:is_r_more_than_two.val≤ 1:=by
          rw [is_r_more_than_two_post,Nat.shiftRight_eq_div_pow]
          have hlt:r1.val/2^127< 2:=by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0< 2 by norm_num))]
            have hpow:(2:Nat)*2^127=2^128:=by
              rw [← pow_succ']
            rw [hpow,r1_post]
            have hsq:r.val*r.val=r.val^2:=by ring
            omega
          omega
        have hi1val:i1.val=is_r_more_than_two.val:=by
          rw [i1_post,UScalar.hcast_val_eq]
          exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega) (by omega)
        have hi2bound:i2.val≤ 2^63:=by
          rw [i2_post]
          calc bit.val*i1.val≤ 2^63*1 :=
                mul_le_mul hbitbound (by omega) (by omega)
                  (pow_nonneg (by norm_num) _)
            _=2^63:=by ring
        rw [I128.max_eq]
        omega
      ·
        set b:Nat:=is_r_more_than_two.val with hbdef
        have hb_le:b≤ 1:=by
          rw [is_r_more_than_two_post,Nat.shiftRight_eq_div_pow]
          have hlt:r1.val/2^127< 2:=by
            rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (show 0< 2 by norm_num))]
            have hpow:(2:Nat)*2^127=2^128:=by
              rw [← pow_succ']
            rw [hpow,r1_post]
            have hsq:r.val*r.val=r.val^2:=by ring
            omega
          omega
        have hi1val:i1.val=b:=by
          rw [i1_post,UScalar.hcast_val_eq]
          exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega) (by omega)
        have hr1val:r1.val=r.val^2:=by
          rw [r1_post]
          ring
        have hr2val:r2.val=r.val^2/2^(63+b):=by
          rw [r2_post,Nat.shiftRight_eq_div_pow,hr1val,i_post]
        have hb_cases:b=0∨b=1:=by omega
        have hr2lo:2^63≤ r2.val:=by
          rw [hr2val]
          rcases hb_cases with hb0|hb1
          · rw [hb0,Nat.le_div_iff_mul_le (Nat.pow_pos (show 0< 2 by norm_num))]
            have h1:(2:Nat)^63*2^(63+0)=(2^63)^2:=by
              rw [← pow_mul,← pow_add]
            rw [h1]
            exact Nat.pow_le_pow_left hrlo 2
          · rw [hb1,Nat.le_div_iff_mul_le (Nat.pow_pos (show 0< 2 by norm_num))]
            have hge:(2:Nat)^127≤ r.val^2:=by
              by_contra hc
              push Not at hc
              have:b=0:=by
                rw [is_r_more_than_two_post,Nat.shiftRight_eq_div_pow,
                  hr1val]
                exact Nat.div_eq_of_lt hc
              omega
            have h1:(2:Nat)^63*2^(63+1)=2^127:=by
              rw [← pow_add]
            omega
        have hr2hi:r2.val< 2^64:=by
          rw [hr2val,Nat.div_lt_iff_lt_mul
            (Nat.pow_pos (show 0< 2 by norm_num))]
          rcases hb_cases with hb0|hb1
          · rw [hb0]
            have hlt:r.val^2< 2^127:=by
              by_contra hc
              push Not at hc
              have:1≤ b:=by
                rw [is_r_more_than_two_post,Nat.shiftRight_eq_div_pow,
                  hr1val,Nat.le_div_iff_mul_le
                    (Nat.pow_pos (show 0< 2 by norm_num))]
                simpa using hc
              omega
            have h1:(2:Nat)^64*2^(63+0)=2^127:=by
              rw [← pow_add]
            omega
          · rw [hb1]
            have h1:(2:Nat)^64*2^(63+1)=2^128:=by
              rw [← pow_add]
            omega
        set u:ℚ:=(r.val:ℚ)/2^63 with hudef
        set u':ℚ:=(r2.val:ℚ)/2^63 with hu'def
        have hu_lo:(1:ℚ)≤ u:=by
          rw [hudef,le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
          have hq:((2^63:Nat):ℚ)≤ (r.val:ℚ):=by
            exact_mod_cast hrlo
          rw [Nat.cast_pow] at hq
          simpa using hq
        have hu'_lo:(1:ℚ)≤ u':=by
          rw [hu'def,le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
          have hq:((2^63:Nat):ℚ)≤ (r2.val:ℚ):=by
            exact_mod_cast hr2lo
          rw [Nat.cast_pow] at hq
          simpa using hq
        have hu_pos:(0:ℚ)< u:=by linarith [hu_lo]
        have hu'_pos:(0:ℚ)< u':=by linarith [hu'_lo]
        have hu'_le:u'≤ u^2/2^b:=by
          have hdiv:(r2.val:ℚ)≤ (r.val:ℚ)^2/2^(63+b):=by
            rw [hr2val,le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
            have h:=Nat.div_mul_le_self (r.val^2) (2^(63+b))
            have hq:(((r.val^2/2^(63+b))*2^(63+b):Nat):ℚ) ≤
                ((r.val^2:Nat):ℚ):=by exact_mod_cast h
            rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow] at hq
            exact hq
          rw [hu'def,hudef]
          have heq:((r.val:ℚ)/2^63)^2/2^b =
              ((r.val:ℚ)^2/2^(63+b))/2^63:=by
            rw [div_pow,pow_add]
            ring
          rw [heq]
          exact div_le_div_of_nonneg_right hdiv
            (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
        have hu'_ge:u^2/2^b≤ u'+1/2^63:=by
          have hdiv:(r.val:ℚ)^2/2^(63+b)< (r2.val:ℚ)+1:=by
            rw [div_lt_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
            have hlt:r.val^2< (r2.val+1)*2^(63+b):=by
              rw [hr2val]
              have hdm:=Nat.div_add_mod (r.val^2) (2^(63+b))
              have hmod:=Nat.mod_lt (r.val^2)
                (show 0< (2:Nat)^(63+b) from
                  Nat.pow_pos (by norm_num))
              nlinarith [hdm,hmod]
            have hq:((r.val^2:Nat):ℚ) <
                (((r2.val+1)*2^(63+b):Nat):ℚ):=by
              exact_mod_cast hlt
            rw [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at hq
            push_cast at hq
            nlinarith [hq]
          rw [hu'def,hudef]
          have heq:((r.val:ℚ)/2^63)^2/2^b =
              ((r.val:ℚ)^2/2^(63+b))/2^63:=by
            rw [div_pow,pow_add]
            ring
          rw [heq]
          have h1:((r.val:ℚ)^2/2^(63+b))/2^63 ≤
              ((r2.val:ℚ)+1)/2^63 :=
            div_le_div_of_nonneg_right hdiv.le
              (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
          refine le_trans h1 ?_
          rw [add_div]
        refine ⟨?_,by rw [precision1_post,hprec];omega⟩
        refine ⟨j+1,2*G+b,by omega,?_,?_,?_,?_,hr2lo,hr2hi,
          ?_,?_⟩
        · rw [precision1_post,hprec]
        · rw [bit1_post,hbit]
          have h1:((2:Int)^(63-j)) >>> 1=2^(63-(j+1)):=by
            rw [Int.shiftRight_eq_div_pow]
            have h2:(2:Int)^(63-j)=2^(63-(j+1))*2:=by
              rw [← pow_succ]
              congr 1
              omega
            rw [h2]
            exact Int.mul_ediv_cancel _ (by norm_num)
          exact h1
        · have h1:2*G+b< 2*2^j:=by omega
          have h2:(2:Nat)^(j+1)=2*2^j:=by
            rw [pow_succ']
          omega
        · rw [log2p_fraction_x641_post,i2_post,hi1val,hacc,hbit]
          have h1:(2:Int)^(64-j)=2*2^(63-j):=by
            rw [← pow_succ']
            congr 1
            omega
          have h2:(2:Int)^(64-(j+1))=2^(63-j):=by
            congr 1
            omega
          rw [h1,h2]
          push_cast
          ring
        ·
          have hsq:((2:ℚ)^G*u)^2≤ (u0^(2^j))^2 :=
            pow_le_pow_left₀
              (mul_nonneg (pow_nonneg (by norm_num) _) hu_pos.le)
              hsandlo 2
          have hU:(u0^(2^j))^2=u0^(2^(j+1)):=by
            rw [← pow_mul,pow_succ]
          rw [hU] at hsq
          have h1:(2:ℚ)^(2*G+b)*u'≤ ((2:ℚ)^G*u)^2:=by
            have h2:(2:ℚ)^(2*G+b)*u' ≤
                (2:ℚ)^(2*G+b)*(u^2/2^b) :=
              mul_le_mul_of_nonneg_left hu'_le (pow_nonneg (by norm_num) _)
            refine le_trans h2 ?_
            rw [pow_add,mul_pow]
            have h3:(2:ℚ)^(2*G)=((2:ℚ)^G)^2:=by
              rw [← pow_mul]
              congr 1
              ring
            rw [h3]
            have h4:((2:ℚ)^G)^2*(2:ℚ)^b*(u^2/2^b) =
                ((2:ℚ)^G)^2*u^2:=by
              rw [mul_assoc,mul_comm ((2:ℚ)^b) (u^2/2^b),
                div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num:(2:ℚ)≠ 0))]
            rw [h4]
          exact le_trans h1 hsq
        ·
          have hsq:(u0^(2^j))^2 ≤
              ((2:ℚ)^G*u*(1+3^j/2^62))^2 :=
            pow_le_pow_left₀ (pow_nonneg (by
                rw [hu0]
                exact div_nonneg (by exact_mod_cast Nat.zero_le _)
                  (pow_nonneg (by norm_num) _)) _)
              hsandhi 2
          have hU:(u0^(2^j))^2=u0^(2^(j+1)):=by
            rw [← pow_mul,pow_succ]
          rw [hU] at hsq
          refine le_trans hsq ?_
          have heps:(0:ℚ)≤ 3^j/2^62 :=
            div_nonneg (pow_nonneg (by norm_num) _)
              (pow_nonneg (by norm_num) _)
          have heps_le:(3:ℚ)^j/2^62≤ 1/2^40:=by
            rw [div_le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) 62)
              (pow_pos (show (0:ℚ)< 2 by norm_num) 40)]
            have h1:(3:ℚ)^j≤ 3^13 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h2:(3:ℚ)^13*2^40≤ 1*2^62:=by
              norm_num
            nlinarith [h1,h2,pow_nonneg (show (0:ℚ)≤ 3 by norm_num) j]
          have hfactor:((1:ℚ)+3^j/2^62)^2*(1+1/2^63) ≤
              1+3^(j+1)/2^62:=by
            have h3succ:(3:ℚ)^(j+1)=3*3^j:=by
              rw [pow_succ]
              ring
            rw [h3succ]
            have heps_ge:(1:ℚ)/2^62≤ 3^j/2^62 :=
              div_le_div_of_nonneg_right
                (one_le_pow₀ (by norm_num:(1:ℚ)≤ 3))
                (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
            have heps_sq:(3^j/2^62:ℚ)*(3^j/2^62) ≤
                (3^j/2^62)*(1/2^40) :=
              mul_le_mul_of_nonneg_left heps_le heps
            nlinarith [heps,heps_le,heps_ge,heps_sq]
          have h1:((2:ℚ)^G*u*(1+3^j/2^62))^2 =
              (2:ℚ)^(2*G+b)*(u^2/2^b) *
                (1+3^j/2^62)^2:=by
            rw [mul_pow,mul_pow,pow_add]
            have h3:(2:ℚ)^(2*G)=((2:ℚ)^G)^2:=by
              rw [← pow_mul]
              congr 1
              ring
            rw [h3,mul_assoc (((2:ℚ)^G)^2) ((2:ℚ)^b)
              (u^2/2^b),mul_comm ((2:ℚ)^b) (u^2/2^b),
              div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num:(2:ℚ)≠ 0))]
          rw [h1]
          have h2:u^2/2^b≤ u'*(1+1/2^63):=by
            have h3:u'+1/2^63≤ u'*(1+1/2^63):=by
              have h4:(1:ℚ)/2^63≤ u'/2^63 :=
                div_le_div_of_nonneg_right hu'_lo
                  (pow_pos (show (0:ℚ)< 2 by norm_num) _).le
              nlinarith [h4,hu'_pos]
            exact le_trans hu'_ge h3
          calc (2:ℚ)^(2*G+b)*(u^2/2^b) *
                (1+3^j/2^62)^2
             ≤ (2:ℚ)^(2*G+b)*(u'*(1+1/2^63)) *
                  (1+3^j/2^62)^2:=by
                apply mul_le_mul_of_nonneg_right _
                  (pow_nonneg (add_nonneg zero_le_one heps) _)
                exact mul_le_mul_of_nonneg_left h2
                  (pow_nonneg (by norm_num) _)
            _=(2:ℚ)^(2*G+b)*u' *
                  ((1+3^j/2^62)^2*(1+1/2^63)):=by
                ring
            _≤ (2:ℚ)^(2*G+b)*u' *
                  (1+3^(j+1)/2^62) :=
                mul_le_mul_of_nonneg_left hfactor
                  (mul_nonneg (pow_nonneg (by norm_num) _) hu'_pos.le)
    · have hi14eq:j=14:=by omega
      rw [hi14eq] at hG hacc hsandlo hsandhi
      step*
      refine ⟨G,by simpa using hG,by simpa using hacc,?_,?_⟩
      · have hu:(1:ℚ)≤ (r.val:ℚ)/2^63:=by
          rw [le_div_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
          have hq:((2^63:Nat):ℚ)≤ (r.val:ℚ):=by
            exact_mod_cast hrlo
          rw [Nat.cast_pow] at hq
          simpa using hq
        have h1:(2:ℚ)^G≤ (2:ℚ)^G*((r.val:ℚ)/2^63):=by
          nth_rewrite 1 [← mul_one ((2:ℚ)^G)]
          exact mul_le_mul_of_nonneg_left hu (pow_nonneg (by norm_num) _)
        refine le_trans h1 ?_
        have h14:(2:Nat)^14=16384:=by norm_num
        rw [h14] at hsandlo
        exact hsandlo
      · have hu:(r.val:ℚ)/2^63< 2:=by
          rw [div_lt_iff₀ (pow_pos (show (0:ℚ)< 2 by norm_num) _)]
          have hq:(r.val:ℚ)< ((2^64:Nat):ℚ):=by
            exact_mod_cast hrhi
          rw [Nat.cast_pow] at hq
          have hpow:(2:ℚ)*2^63=2^64:=by
            rw [← pow_succ']
          rw [hpow]
          exact hq
        have h1:(2:ℚ)^G*((r.val:ℚ)/2^63) *
              (1+3^14/2^62) ≤
            (2:ℚ)^(G+1)*(1+3^14/2^62):=by
          apply mul_le_mul_of_nonneg_right _
            (by norm_num:(0:ℚ)≤ 1+3^14/2^62)
          have h2:(2:ℚ)^G*((r.val:ℚ)/2^63) ≤
              (2:ℚ)^G*2 :=
            mul_le_mul_of_nonneg_left hu.le (pow_nonneg (by norm_num) _)
          refine le_trans h2 ?_
          rw [pow_succ]
        refine le_trans ?_ h1
        have h14:(2:Nat)^14=16384:=by norm_num
        rw [h14] at hsandhi
        exact hsandhi
  · refine ⟨0,0,by norm_num,rfl,by norm_num,by norm_num,by norm_num,
      hr0lo,hr0hi,?_,?_⟩
    · simp [hu0]
    · have hu:(0:ℚ)≤ (r0.val:ℚ)/2^63 :=
        div_nonneg (by exact_mod_cast Nat.zero_le _)
          (pow_nonneg (by norm_num) _)
      simp [hu0]
      nlinarith [hu]
theorem z78 (t:Int):0≤ z140 t:=by
  unfold z140
  split_ifs
  · exact pow_nonneg z130.le _
  · exact pow_nonneg z120.le _
theorem z5 {p m G:Nat} {s:Int}
    (hm32:32≤ m) (hm95:m≤ 95) (hG:G< 16384)
    (hloop:(2:ℚ)^G≤ ((p:ℚ)/2^m)^16384)
    (hs_bound:s*2^64≤ (((m:Int)-64)*2^32+G*2^18) *
      59543866431248-184467440737095516)
    (hs_lo : -443636≤ s) (hs_hi:s≤ 443636) :
    z131 s≤ p:=by
  have hcmp:=z89 hm32 hm95 hG hloop hs_bound (by omega)
  have happ:=(z56 hs_lo hs_hi).2
  have hsq:((z131 s:Nat):ℚ)^2≤ (p:ℚ)^2:=by
    refine le_trans happ (le_trans ?_ hcmp)
    rw [mul_comm (1+1/(2:ℚ)^25) _]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg
      (pow_nonneg (show (0:ℚ)≤ 2 by norm_num) _) (z78 s))
    norm_num
  have hsqN:(z131 s)^2≤ p^2:=by
    have h:=hsq
    push_cast at h
    exact_mod_cast h
  by_contra hc
  push Not at hc
  have hlt:p^2< (z131 s)^2 :=
    Nat.pow_lt_pow_left hc (by norm_num)
  omega
theorem z6 {p m G:Nat} {s:Int}
    (hm32:32≤ m) (hm95:m≤ 95) (hG:G< 16384) (hp:0< p)
    (hloop:((p:ℚ)/2^m)^16384 ≤
      (2:ℚ)^(G+1)*(1+1/2^38))
    (hs_bound:(((m:Int)-64)*2^32+G*2^18)*59543866431248 +
      15793534762490258745< s*2^64)
    (hs_lo : -443636≤ s) (hs_hi:s≤ 443636) :
    p< z131 s:=by
  have hcmp:=z90 hm32 hm95 hG hloop hs_bound (by omega) (by omega)
  have happ:=(z56 hs_lo hs_hi).1
  have hsq:(p:ℚ)^2< ((z131 s:Nat):ℚ)^2:=by
    have hpq:(0:ℚ)< p:=by exact_mod_cast hp
    have h1:(p:ℚ)^2< (p:ℚ)^2*(1+1/2^23) *
        (1-1/2^25):=by
      have hfactor:(1:ℚ)< (1+1/2^23)*(1-1/2^25):=by
        norm_num
      calc (p:ℚ)^2=(p:ℚ)^2*1:=by ring
        _< (p:ℚ)^2*((1+1/2^23)*(1-1/2^25)) :=
            mul_lt_mul_of_pos_left hfactor (pow_pos hpq _)
        _=(p:ℚ)^2*(1+1/2^23)*(1-1/2^25):=by ring
    refine lt_of_lt_of_le h1 ?_
    calc (p:ℚ)^2*(1+1/2^23)*(1-1/2^25)
       ≤ ((2:ℚ)^128*z140 s)*(1-1/2^25) :=
          mul_le_mul_of_nonneg_right hcmp (by norm_num)
      _=(1-1/2^25)*((2:ℚ)^128*z140 s):=by ring
      _≤ ((z131 s:Nat):ℚ)^2:=happ
  have hsqN:p^2< (z131 s)^2:=by
    have h:=hsq
    push_cast at h
    exact_mod_cast h
  by_contra hc
  push Not at hc
  have hle:(z131 s)^2≤ p^2 :=
    Nat.pow_le_pow_left hc 2
  omega
theorem z121 {p m G:Nat} {slo shi t:Int}
    (hm32:32≤ m) (hm95:m≤ 95) (hG:G< 16384) (hp:0< p)
    (hp_lo:4295048016≤ p)
    (hloop_lo:(2:ℚ)^G≤ ((p:ℚ)/2^m)^16384)
    (hloop_hi:((p:ℚ)/2^m)^16384 ≤
      (2:ℚ)^(G+1)*(1+1/2^38))
    (hslo_bound:slo*2^64 ≤
      (((m:Int)-64)*2^32+G*2^18)*59543866431248 -
        184467440737095516)
    (hshi_bound:(((m:Int)-64)*2^32+G*2^18) *
        59543866431248+15793534762490258745< (shi+1)*2^64)
    (hslo_ge : -443637≤ slo) (hshi_le:shi≤ 443636)
    (hshi_ge : -443636≤ shi) (hslo_le_shi:slo≤ shi)
    (hshi_le_slo1:shi≤ slo+1)
    (ht_cases:(slo=shi∧t=slo) ∨
      (slo< shi∧((z131 shi≤ p∧t=shi) ∨
        (p< z131 shi∧t=slo)))) :
    -443636≤ t∧t≤ 443636∧z131 t≤ p ∧
      ∀ t':Int,t< t'→t'≤ 443636→p< z131 t':=by
  have hprice_lo:∀ s:Int,-443636≤ s→s≤ 443636 →
      s*2^64≤ (((m:Int)-64)*2^32+G*2^18) *
        59543866431248-184467440737095516→z131 s≤ p :=
    fun s h1 h2 h3=>z5 hm32 hm95 hG hloop_lo h3 h1 h2
  have hprice_hi:∀ s:Int,-443636≤ s→s≤ 443636 →
      (((m:Int)-64)*2^32+G*2^18)*59543866431248 +
        15793534762490258745< s*2^64→p< z131 s :=
    fun s h1 h2 h3=>z6 hm32 hm95 hG hp hloop_hi h3
      h1 h2
  have hupper:∀ s:Int,s< 443636→shi≤ s→p< z131 (s+1):=by
    intro s hs hs2
    apply hprice_hi (s+1) (by omega) (by omega)
    have h1:(shi+1)*2^64≤ (s+1)*2^64:=by
      apply Int.mul_le_mul_of_nonneg_right _ (by positivity)
      omega
    omega
  rcases ht_cases with ⟨heq,ht⟩|⟨hlt,hcase⟩
  · rw [ht]
    have htlo : -443636≤ slo:=by omega
    refine ⟨htlo,by omega,hprice_lo slo htlo (by omega) hslo_bound,?_⟩
    intro t' ht' ht'hi
    have h1:p< z131 (slo+1):=hupper slo (by omega) (by omega)
    exact lt_of_lt_of_le h1 (z77 (by omega) (by omega) ht'hi)
  · rcases hcase with ⟨hprice,ht⟩|⟨hprice,ht⟩
    · rw [ht]
      refine ⟨hshi_ge,hshi_le,hprice,?_⟩
      intro t' ht' ht'hi
      have h1:p< z131 (shi+1):=hupper shi (by omega) le_rfl
      exact lt_of_lt_of_le h1 (z77 (by omega) (by omega) ht'hi)
    · rw [ht]
      have htlo : -443636≤ slo:=by
        by_contra hc
        push Not at hc
        have hslo_eq:slo=-443637:=by omega
        have hshi_eq:shi=-443636:=by omega
        rw [hshi_eq] at hprice
        have hprice_eq:z131 (-443636)=4295048016:=by
          decide
        omega
      refine ⟨htlo,by omega,hprice_lo slo htlo (by omega) hslo_bound,?_⟩
      intro t' ht' ht'hi
      have h1:z131 shi≤ z131 t' :=
        z77 hshi_ge (by omega) ht'hi
      omega
theorem z57 {x:I128} (hlo : -443637≤ x.val)
    (hhi:x.val≤ 443637) :
    ∃ y:I32,
      I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x =
        ok (.Ok y)∧y.val=x.val:=by
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  simp only [IScalar.tryMkOpt]
  split_ifs with h
  · exact ⟨_,rfl,by simp at *⟩
  · exfalso
    simp [IScalar.check_bounds] at h
    omega
theorem z58 :
    (1+(3:ℚ)^14/2^62)*(1+1/2^63)^16384 ≤
      1+1/2^38:=by
  have hpow:(1+1/(2:ℚ)^63)^16384≤ 1+1/2^48:=by
    have h:=z33 (x:=1/(2:ℚ)^63) (by norm_num)
      16384 (by norm_num)
    refine le_trans h ?_
    norm_num
  have hfac:(1:ℚ)+3^14/2^62≤ 1+1/2^39:=by
    norm_num
  calc (1+(3:ℚ)^14/2^62)*(1+1/2^63)^16384
     ≤ (1+1/2^39)*(1+1/2^48) :=
        mul_le_mul hfac hpow (by norm_num) (by norm_num)
    _≤ 1+1/2^38:=by norm_num
theorem z49 {x:I128} (hlo : -443637≤ x.val)
    (hhi:x.val≤ 443637) :
    I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x
     ⦃r=>∃ y:I32,r=.Ok y∧y.val=x.val⦄:=by
  obtain ⟨y,hy,hyv⟩:=z57 hlo hhi
  rw [hy]
  simp only [WP.spec_ok]
  exact ⟨y,rfl,hyv⟩
theorem z35 {t:I32} {q:U128}
    (hlo : -443636≤ t.val) (hhi:t.val≤ 443636)
    (hq:tick_math.sqrt_price_from_tick_index t=ok q) :
    q.val=z131 t.val:=by
  have h:=z74 (z2 hlo hhi)
  obtain ⟨q',hq',hqv⟩:=h
  rw [hq] at hq'
  have hqq:q=q':=by
    simpa using hq'
  subst hqq
  rw [hqv]
  rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem z59 {p:U128} {m:Nat}
    {li:I128} {r:U128}
    (hm32:32≤ m) (hm95:m≤ 95)
    (hlo:4295048016≤ p.val)
    (hlogint:li.val=((m:Int)-64)*2^32)
    (hrlo:2^63≤ r.val) (hrhi:r.val< 2^64)
    (hu0_le:(r.val:ℚ)/2^63≤ (p.val:ℚ)/2^m)
    (hu0_ge:(p.val:ℚ)/2^m ≤
      (r.val:ℚ)/2^63*(1+1/2^63)) :
    (do
      let lf ←
        tick_math.tick_index_from_sqrt_price_loop
          9223372036854775808#i128 0#u32 0#i128 r
      let lg ← lf >>> 32#i32
      let log2p_x32 ← li+lg
      let lb ← log2p_x32*tick_math.LOG_B_2_X32
      let i4 ← lb-tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64
      let i5 ← i4 >>> 64#i32
      let r1 ← I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from i5
      let tl ←
        core.result.Result.unwrap
          core.num.error.TryFromIntError.Insts.CoreFmtDebug r1
      let i6 ← lb+tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64
      let i7 ← i6 >>> 64#i32
      let r2 ← I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from i7
      let th ←
        core.result.Result.unwrap
          core.num.error.TryFromIntError.Insts.CoreFmtDebug r2
      if tl=th then ok tl
      else
        let aq ←
          tick_math.sqrt_price_from_tick_index th
        if aq≤ p then ok th
        else ok tl)
     ⦃t=>-443636≤ t.val∧t.val≤ 443636 ∧
        (∃ q:U128,
          tick_math.sqrt_price_from_tick_index t=ok q ∧
          q.val≤ p.val) ∧
        ∀ (t':I32) (q':U128),t.val< t'.val →
          t'.val≤ 443636 →
          tick_math.sqrt_price_from_tick_index t'=ok q' →
          p.val< q'.val⦄:=by
  have s10:=@z91 r ((r.val:ℚ)/2^63) hrlo hrhi rfl
  step*
  · have hfrac:lg.val=G*2^18:=by
      rw [lg_post,lf_post,
        Int.shiftRight_eq_div_pow]
      have h1:((G:Int)*2^50)=(G*2^18)*2^32:=by
        push_cast
        ring
      rw [h1]
      exact Int.mul_ediv_cancel _ (by norm_num)
    have hL:log2p_x32.val=((m:Int)-64)*2^32+G*2^18:=by
      rw [log2p_x32_post,hlogint,hfrac]
    have hK:(tick_math.LOG_B_2_X32).val=59543866431248:=by
      simp [tick_math.LOG_B_2_X32]
    rw [hL,hK,I128.min_eq]
    have hbound:|(((m:Int)-64)*2^32+G*2^18) *
        59543866431248|≤ 137438953472*59543866431248:=by
      rw [abs_mul]
      have hKabs:|(59543866431248:Int)|=59543866431248:=by norm_num
      rw [hKabs]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [abs_le]
      constructor<;>omega
    have hnum:(137438953472:Int)*59543866431248 ≤
        170141183460469231731687303715884105728:=by norm_num
    have:=abs_le.mp (le_trans hbound hnum)
    omega
  · have hfrac:lg.val=G*2^18:=by
      rw [lg_post,lf_post,
        Int.shiftRight_eq_div_pow]
      have h1:((G:Int)*2^50)=(G*2^18)*2^32:=by
        push_cast
        ring
      rw [h1]
      exact Int.mul_ediv_cancel _ (by norm_num)
    have hL:log2p_x32.val=((m:Int)-64)*2^32+G*2^18:=by
      rw [log2p_x32_post,hlogint,hfrac]
    have hK:(tick_math.LOG_B_2_X32).val=59543866431248:=by
      simp [tick_math.LOG_B_2_X32]
    rw [hL,hK,I128.max_eq]
    have hbound:|(((m:Int)-64)*2^32+G*2^18) *
        59543866431248|≤ 137438953472*59543866431248:=by
      rw [abs_mul]
      have hKabs:|(59543866431248:Int)|=59543866431248:=by norm_num
      rw [hKabs]
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      rw [abs_le]
      constructor<;>omega
    have hnum:(137438953472:Int)*59543866431248 ≤
        170141183460469231731687303715884105727:=by norm_num
    have:=abs_le.mp (le_trans hbound hnum)
    omega
  ·
    have hfrac:lg.val=G*2^18:=by
      rw [lg_post,lf_post,
        Int.shiftRight_eq_div_pow]
      have h1:((G:Int)*2^50)=(G*2^18)*2^32:=by
        push_cast
        ring
      rw [h1]
      exact Int.mul_ediv_cancel _ (by norm_num)
    have hL:log2p_x32.val=((m:Int)-64)*2^32+G*2^18:=by
      rw [log2p_x32_post,hlogint,hfrac]
    have hK:(tick_math.LOG_B_2_X32).val=59543866431248:=by
      simp [tick_math.LOG_B_2_X32]
    have hml:(tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64).val =
        184467440737095516:=by
      simp [tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64]
    have hmu:(tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64).val =
        15793534762490258745:=by
      simp [tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
    have hlogbp:lb.val =
        (((m:Int)-64)*2^32+G*2^18)*59543866431248:=by
      rw [lb_post,hL,hK]
    rw [hlogbp,hml,I128.min_eq]
    omega
  ·
    have hfrac:lg.val=G*2^18:=by
      rw [lg_post,lf_post,
        Int.shiftRight_eq_div_pow]
      have h1:((G:Int)*2^50)=(G*2^18)*2^32:=by
        push_cast
        ring
      rw [h1]
      exact Int.mul_ediv_cancel _ (by norm_num)
    have hL:log2p_x32.val=((m:Int)-64)*2^32+G*2^18:=by
      rw [log2p_x32_post,hlogint,hfrac]
    have hK:(tick_math.LOG_B_2_X32).val=59543866431248:=by
      simp [tick_math.LOG_B_2_X32]
    have hml:(tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64).val =
        184467440737095516:=by
      simp [tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64]
    have hmu:(tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64).val =
        15793534762490258745:=by
      simp [tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
    have hlogbp:lb.val =
        (((m:Int)-64)*2^32+G*2^18)*59543866431248:=by
      rw [lb_post,hL,hK]
    rw [hlogbp,hml,I128.max_eq]
    omega
  ·
    have hfrac:lg.val=G*2^18:=by
      rw [lg_post,lf_post,
        Int.shiftRight_eq_div_pow]
      have h1:((G:Int)*2^50)=(G*2^18)*2^32:=by
        push_cast
        ring
      rw [h1]
      exact Int.mul_ediv_cancel _ (by norm_num)
    have hL:log2p_x32.val=((m:Int)-64)*2^32+G*2^18:=by
      rw [log2p_x32_post,hlogint,hfrac]
    have hK:(tick_math.LOG_B_2_X32).val=59543866431248:=by
      simp [tick_math.LOG_B_2_X32]
    have hml:(tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64).val =
        184467440737095516:=by
      simp [tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64]
    have hmu:(tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64).val =
        15793534762490258745:=by
      simp [tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
    have hlogbp:lb.val =
        (((m:Int)-64)*2^32+G*2^18)*59543866431248:=by
      rw [lb_post,hL,hK]
    have hi4:i4.val =
        (((m:Int)-64)*2^32+G*2^18)*59543866431248 -
          184467440737095516:=by
      rw [i4_post,hlogbp,hml]
    have hi5:i5.val =
        ((((m:Int)-64)*2^32+G*2^18)*59543866431248 -
          184467440737095516)/2^64:=by
      rw [i5_post,Int.shiftRight_eq_div_pow,hi4]
      norm_num
    have hi5lo : -443637≤ i5.val:=by omega
    have hi5hi:i5.val≤ 443637:=by omega
    have s22:=z49 (x:=i5) hi5lo hi5hi
    step with s22 as ⟨r1,ylow,hylow,hylowv⟩
    step as ⟨tl,tl_post⟩ by
      exact ⟨ylow,hylow⟩
    step as ⟨i6,i6_post⟩ by
      rw [I128.min_eq,I128.max_eq] at *
      omega
    step as ⟨i7,i7_post,i7_post1⟩
    have hi6:i6.val =
        (((m:Int)-64)*2^32+G*2^18)*59543866431248 +
          15793534762490258745:=by
      rw [i6_post,hlogbp,hmu]
    have hi7:i7.val =
        ((((m:Int)-64)*2^32+G*2^18)*59543866431248 +
          15793534762490258745)/2^64:=by
      rw [i7_post,Int.shiftRight_eq_div_pow,hi6]
      norm_num
    have hi7lo : -443637≤ i7.val:=by omega
    have hi7hi:i7.val≤ 443637:=by omega
    have s21:=z49 (x:=i7) hi7lo hi7hi
    step with s21 as ⟨r2,yhigh,hyhigh,hyhighv⟩
    step as ⟨th,th_post⟩ by
      exact ⟨yhigh,hyhigh⟩
    have htlow:tl.val=i5.val:=by
      have h:tl=ylow:=by
        have h2:core.result.Result.Ok tl=core.result.Result.Ok ylow :=
          tl_post.symm.trans hylow
        simpa using h2
      rw [h,hylowv]
    have hthigh:th.val=i7.val:=by
      have h:th=yhigh:=by
        have h2:core.result.Result.Ok th=core.result.Result.Ok yhigh :=
          th_post.symm.trans hyhigh
        simpa using h2
      rw [h,hyhighv]
    have hslo_lo:tl.val*2^64 ≤
        (((m:Int)-64)*2^32+G*2^18)*59543866431248 -
          184467440737095516:=by omega
    have hslo_hi:(((m:Int)-64)*2^32+G*2^18) *
          59543866431248-184467440737095516 <
        (tl.val+1)*2^64:=by omega
    have hshi_lo:th.val*2^64 ≤
        (((m:Int)-64)*2^32+G*2^18)*59543866431248 +
          15793534762490258745:=by omega
    have hshi_hi:(((m:Int)-64)*2^32+G*2^18) *
          59543866431248+15793534762490258745 <
        (th.val+1)*2^64:=by omega
    have hslo_ge : -443637≤ tl.val:=by omega
    have hshi_le:th.val≤ 443636:=by omega
    have hshi_ge : -443636≤ th.val:=by omega
    have hslo_le_shi:tl.val≤ th.val:=by omega
    have hshi_le_slo1:th.val≤ tl.val+1:=by omega
    have hr_nonneg:(0:ℚ)≤ (r.val:ℚ)/2^63 :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num)
    have hp_nonneg:(0:ℚ)≤ (p.val:ℚ)/2^m :=
      div_nonneg (Nat.cast_nonneg _) (by positivity)
    have hloop_lo:(2:ℚ)^G≤ ((p.val:ℚ)/2^m)^16384 :=
      le_trans lf_post1
        (pow_le_pow_left₀ hr_nonneg hu0_le 16384)
    have hloop_hi:((p.val:ℚ)/2^m)^16384 ≤
        (2:ℚ)^(G+1)*(1+1/2^38):=by
      calc ((p.val:ℚ)/2^m)^16384
         ≤ ((r.val:ℚ)/2^63*(1+1/2^63))^16384 :=
            pow_le_pow_left₀ hp_nonneg hu0_ge 16384
        _=((r.val:ℚ)/2^63)^16384*(1+1/2^63)^16384 :=
            mul_pow _ _ _
        _≤ (2:ℚ)^(G+1)*(1+3^14/2^62) *
              (1+1/2^63)^16384 :=
            mul_le_mul_of_nonneg_right lf_post2
              (pow_nonneg (by norm_num) _)
        _=(2:ℚ)^(G+1) *
              ((1+3^14/2^62)*(1+1/2^63)^16384):=by
            ring
        _≤ (2:ℚ)^(G+1)*(1+1/2^38) :=
            mul_le_mul_of_nonneg_left z58
              (pow_nonneg (by norm_num) _)
    have hpost_of:∀ tk:I32,
        (tl.val=th.val∧tk.val=tl.val) ∨
          (tl.val< th.val ∧
            ((z131 th.val≤ p.val∧tk.val=th.val) ∨
              (p.val< z131 th.val ∧
                tk.val=tl.val))) →
        -443636≤ tk.val∧tk.val≤ 443636 ∧
          (∃ q:U128,
            tick_math.sqrt_price_from_tick_index tk=ok q ∧
            q.val≤ p.val) ∧
          ∀ (t':I32) (q':U128),tk.val< t'.val →
            t'.val≤ 443636 →
            tick_math.sqrt_price_from_tick_index t'=ok q' →
            p.val< q'.val:=by
      intro tk hc
      have hf:=z121 hm32 hm95 G_post (by omega) hlo hloop_lo
        hloop_hi hslo_lo hshi_hi hslo_ge hshi_le hshi_ge hslo_le_shi
        hshi_le_slo1 hc
      refine ⟨hf.1,hf.2.1,?_,?_⟩
      · obtain ⟨q,hq,-⟩:=z74
          (z2 hf.1 hf.2.1)
        exact ⟨q,hq,by
          rw [z35 hf.1 hf.2.1 hq]
          exact hf.2.2.1⟩
      · intro t' q' hlt hhi hq'
        rw [z35 (by omega) hhi hq']
        exact hf.2.2.2 t' hlt hhi
    split_ifs with heq
    · simp only [WP.spec_ok]
      apply hpost_of
      left
      exact ⟨congrArg (fun x:I32=>x.val) heq,rfl⟩
    · have hlt:tl.val< th.val:=by
        have hne:tl.val≠ th.val:=by
          intro h
          exact heq (IScalar.eq_of_val_eq h)
        omega
      have s20:=z2
        (t:=th) hshi_ge hshi_le
      step with s20 as ⟨qhigh,qhigh_post⟩
      have hqval:qhigh.val=z131 th.val:=by
        rw [qhigh_post]
        rfl
      split_ifs with hle
      · simp only [WP.spec_ok]
        apply hpost_of
        right
        refine ⟨hlt,Or.inl ⟨?_,rfl⟩⟩
        rw [← hqval]
        exact hle
      · simp only [WP.spec_ok]
        apply hpost_of
        right
        refine ⟨hlt,Or.inr ⟨?_,rfl⟩⟩
        rw [← hqval]
        exact lt_of_not_ge hle
theorem z105 {p m:Nat} (hm:64≤ m)
    (hplo:2^m≤ p) (hphi:p< 2^(m+1)) :
    2^63≤ p/2^(m-63)∧p/2^(m-63)< 2^64 ∧
      ((p/2^(m-63):Nat):ℚ)/2^63≤ (p:ℚ)/2^m ∧
      (p:ℚ)/2^m≤ ((p/2^(m-63):Nat):ℚ)/2^63 *
        (1+1/2^63):=by
  obtain ⟨s,rfl⟩:∃ s,m=63+s:=⟨m-63,by omega⟩
  have hs:63+s-63=s:=by omega
  rw [hs]
  have hpowm:(2:Nat)^(63+s)=2^63*2^s:=by
    rw [pow_add]
  have hpowm1:(2:Nat)^(63+s+1)=2^64*2^s:=by
    have e:63+s+1=64+s:=by omega
    rw [e,pow_add]
  have hrlo:2^63≤ p/2^s:=by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num:0< 2))]
    omega
  have hrhi:p/2^s< 2^64:=by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by norm_num:0< 2))]
    omega
  refine ⟨hrlo,hrhi,?_,?_⟩
  · have h1:((p/2^s:Nat):ℚ)≤ (p:ℚ)/2^s :=
      by
      rw [le_div_iff₀ (by positivity:(0:ℚ)< 2^s)]
      have h:=Nat.div_mul_le_self p (2^s)
      have hq:((p/2^s*2^s:Nat):ℚ)≤ p:=by
        exact_mod_cast h
      push_cast at hq
      nlinarith [hq]
    have h2:((p/2^s:Nat):ℚ)/2^63 ≤
        ((p:ℚ)/2^s)/2^63 :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    refine le_trans h2 ?_
    rw [div_div,pow_add,mul_comm ((2:ℚ)^s) ((2:ℚ)^63)]
  · have hlt:p< (p/2^s+1)*2^s:=by
      have hmod:=Nat.div_add_mod p (2^s)
      have hmodlt:p % 2^s< 2^s :=
        Nat.mod_lt _ (Nat.pow_pos (by norm_num:0< 2))
      have hexp:(p/2^s+1)*2^s =
          p/2^s*2^s+2^s:=by ring
      have hcomm:p/2^s*2^s=2^s*(p/2^s):=by ring
      omega
    have h1:(p:ℚ)/2^(63+s) ≤
        (((p/2^s:Nat):ℚ)+1)/2^63:=by
      have hltq:(p:ℚ)≤ (((p/2^s:Nat):ℚ)+1)*2^s:=by
        have h:=hlt.le
        have hcast:(((p/2^s+1)*2^s:Nat):ℚ) =
            (((p/2^s:Nat):ℚ)+1)*2^s:=by
          push_cast
          ring
        have h2:(p:ℚ)≤ (((p/2^s+1)*2^s:Nat):ℚ):=by
          exact_mod_cast h
        rwa [hcast] at h2
      calc (p:ℚ)/2^(63+s)
         ≤ ((((p/2^s:Nat):ℚ)+1)*2^s)/2^(63+s) :=
            div_le_div_of_nonneg_right hltq (by positivity)
        _=(((p/2^s:Nat):ℚ)+1)/2^63:=by
            rw [pow_add,mul_div_mul_right _ _
              (by positivity:(2:ℚ)^s≠ 0)]
    refine le_trans h1 ?_
    have hrq:(1:ℚ)≤ ((p/2^s:Nat):ℚ)/2^63:=by
      rw [le_div_iff₀ (by norm_num:(0:ℚ)< 2^63)]
      have h:(2:ℚ)^63≤ ((p/2^s:Nat):ℚ):=by
        exact_mod_cast hrlo
      nlinarith
    rw [add_div]
    have hmul:=mul_le_mul_of_nonneg_right hrq
      (show (0:ℚ)≤ 1/2^63 by norm_num)
    nlinarith [hmul]
theorem z106 {p m:Nat} (hm:m≤ 63)
    (hplo:2^m≤ p) (hphi:p< 2^(m+1)) :
    2^63≤ p*2^(63-m)∧p*2^(63-m)< 2^64 ∧
      ((p*2^(63-m):Nat):ℚ)/2^63≤ (p:ℚ)/2^m ∧
      (p:ℚ)/2^m≤ ((p*2^(63-m):Nat):ℚ)/2^63 *
        (1+1/2^63):=by
  obtain ⟨s,hs2,rfl⟩:∃ s,s≤ 63∧m=63-s :=
    ⟨63-m,by omega,by omega⟩
  have hs1:63-(63-s)=s:=by omega
  rw [hs1]
  have hpow63:(2:Nat)^63=2^(63-s)*2^s:=by
    rw [← pow_add]
    congr 1
    omega
  have hpow64:(2:Nat)^64=2^(63-s+1)*2^s:=by
    rw [← pow_add]
    congr 1
    omega
  have hrlo:2^63≤ p*2^s:=by
    rw [hpow63]
    exact Nat.mul_le_mul_right _ hplo
  have hrhi:p*2^s< 2^64:=by
    rw [hpow64]
    exact Nat.mul_lt_mul_of_pos_right hphi
      (Nat.pow_pos (by norm_num:0< 2))
  have heq:((p*2^s:Nat):ℚ)/2^63=(p:ℚ)/2^(63-s):=by
    have hpow63q:(2:ℚ)^63=2^(63-s)*2^s:=by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow63q]
    push_cast
    rw [mul_div_mul_right _ _ (by positivity:(2:ℚ)^s≠ 0)]
  refine ⟨hrlo,hrhi,le_of_eq heq,?_⟩
  rw [← heq]
  have hnonneg:(0:ℚ)≤ ((p*2^s:Nat):ℚ)/2^63 :=
    div_nonneg (Nat.cast_nonneg _) (by norm_num)
  nlinarith [hnonneg]
theorem z92 (p:U128) (hlo:4295048016≤ p.val)
    (hhi:p.val≤ 79226673515401279992447579055) :
    tick_math.tick_index_from_sqrt_price p
     ⦃t=>-443636≤ t.val∧t.val≤ 443636 ∧
        (∃ q:U128,
          tick_math.sqrt_price_from_tick_index t=ok q ∧
          q.val≤ p.val) ∧
        ∀ (t':I32) (q':U128),t.val< t'.val →
          t'.val≤ 443636 →
          tick_math.sqrt_price_from_tick_index t'=ok q' →
          p.val< q'.val⦄:=by
  set m:Nat:=Nat.log 2 p.val with hmdef
  have hp0:p.val≠ 0:=by omega
  have hplo2:2^m≤ p.val:=Nat.pow_log_le_self 2 hp0
  have hphi2:p.val< 2^(m+1):=Nat.lt_pow_succ_log_self (by norm_num) _
  have hm32:32≤ m:=by
    by_contra hc
    push Not at hc
    have h1:(2:Nat)^(m+1)≤ 2^32 :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h1
    omega
  have hm95:m≤ 95:=by
    by_contra hc
    push Not at hc
    have h1:(2:Nat)^96≤ 2^m :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h1
    omega
  have hlead:(core.num.U128.leading_zeros p).val=127-m:=by
    have hbv:p.bv≠ 0:=by
      intro h
      apply hp0
      have h2:p.bv.toNat=0:=by
        rw [h]
        rfl
      exact h2
    simp only [core.num.U128.leading_zeros,BitVec.leadingZeros,hmdef]
    rw [if_neg hbv]
    have hlog95:Nat.log 2 p.val≤ 95:=by omega
    show (BitVec.ofNat 32 (128-Nat.log 2 p.val-1)).toNat =
      127-Nat.log 2 p.val
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  unfold tick_math.tick_index_from_sqrt_price
  step* by omega
  · have hi:i.val=127-m:=by
      rw [i_post]
      exact hlead
    have hmsb:msb.val=m:=by omega
    have hi2:i2.val=(m:Int):=by
      rw [i2_post,UScalar.hcast_val_eq,hmsb]
      exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega)
        (by omega)
    rw [hi2,I128.min_eq]
    have h64:(64#i128:I128).val=64:=rfl
    omega
  · have hi:i.val=127-m:=by
      rw [i_post]
      exact hlead
    have hmsb:msb.val=m:=by omega
    have hi2:i2.val=(m:Int):=by
      rw [i2_post,UScalar.hcast_val_eq,hmsb]
      exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega)
        (by omega)
    have hi3:i3.val=(m:Int)-64:=by omega
    have hlogint:log2p_integer_x32.val=((m:Int)-64)*2^32:=by
      rw [log2p_integer_x32_post,hi3,Int.shiftLeft_eq]
      have hsize:I128.size=2^128:=by
        simp only [I128.size,I128.numBits,IScalarTy.I128_numBits_eq]
      rw [hsize]
      exact Aeneas.Arith.Int.bmod_pow2_eq_of_inBounds 127 _ (by omega)
        (by omega)
    split_ifs with hmsb64
    · have hmsb64v:64≤ msb.val:=hmsb64
      have hm64:64≤ m:=by omega
      step as ⟨i4,i4_post,i4_post1⟩
      unfold Shared0U128.Insts.CoreOpsBitShrU32U128.shr
      step as ⟨r,r_post,r_post1⟩
      have hrval:r.val=p.val/2^(m-63):=by
        rw [r_post,i4_post,hmsb,Nat.shiftRight_eq_div_pow]
      obtain ⟨hrlo,hrhi,hu0_le,hu0_ge⟩ :=
        z105 hm64 hplo2 hphi2
      rw [← hrval] at hrlo hrhi hu0_le hu0_ge
      exact z59 hm32 hm95 hlo hlogint hrlo hrhi hu0_le hu0_ge
    · have hmsb63v:¬ 64≤ msb.val:=hmsb64
      have hm63:m≤ 63:=by omega
      step as ⟨i4,i4_post,i4_post1⟩
      unfold Shared0U128.Insts.CoreOpsBitShlU32U128.shl
      step as ⟨r,r_post,r_post1⟩
      obtain ⟨hrlo,hrhi,hu0_le,hu0_ge⟩ :=
        z106 hm63 hplo2 hphi2
      have hrval:r.val=p.val*2^(63-m):=by
        have hshift:p.val <<< i4.val=p.val*2^(63-m):=by
          rw [Nat.shiftLeft_eq,i4_post,hmsb]
        have hsize:U128.size=2^128:=by
          simp only [U128.size,U128.numBits,UScalarTy.U128_numBits_eq]
        rw [r_post,hshift,hsize]
        exact Nat.mod_eq_of_lt (by omega)
      rw [← hrval] at hrlo hrhi hu0_le hu0_ge
      exact z59 hm32 hm95 hlo hlogint hrlo hrhi hu0_le hu0_ge
theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  obtain ⟨t,ht,hpost⟩:=z74 (z92 p hlo hhi)
  exact ⟨t,ht,hpost⟩
