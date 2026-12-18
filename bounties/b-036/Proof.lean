import AmmMath.TickMath

open AmmMath.TickMath

namespace B036aux

def scale : Nat := 1000000000000

def pairs : List (Nat × Nat) :=
  [(0xfffcb933bd6fb800, 999986001951),
    (0xfff97272373d4000, 999934006601),
    (0xfff2e50f5f657000, 999832023598),
    (0xffe5caca7e10f000, 999630087984),
    (0xffcb9843d60f7000, 999228337492),
    (0xff973b41fa98e800, 998427317621),
    (0xff2ea16466c9b000, 996829197349),
    (0xfe5dee046a9a3800, 993642613974),
    (0xfcbe86c7900bb000, 987301949054),
    (0xf987a7253ac65800, 974743694239),
    (0xf3392b0822bb6000, 950106267329),
    (0xe7159475a2caf000, 902685670870),
    (0xd097f3bdfd2f2000, 814828383137),
    (0xa9f746462d9f8000, 663935998858),
    (0x70d869a156f31c00, 440805720909),
    (0x31be135f97ed3200, 194307740508),
    (0x9aa508b5b85a500, 37755195980),
    (0x5d6af8dedc582c, 1425446271),
    (0x2216e584f5fa, 2031890)]

def prodBits : List (Nat × Nat) → Nat → Nat
  | [], _ => 1
  | (c, _) :: rest, a => (if a % 2 = 1 then c else Q64) * prodBits rest (a / 2)

def bhead : List (Nat × Nat) → Nat
  | [] => scale
  | (_, B) :: _ => B

def Rel : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | k, (c, B) :: rest =>
      c * scale ≤ B * Q64 ∧
      (2 ^ (k + 1) ≤ 443636 → bhead rest * Q64 ≤ B * c) ∧
      Rel (k + 1) rest

theorem rel_pairs : Rel 0 pairs := by
  unfold pairs
  repeat' apply And.intro
  all_goals first
    | decide
    | trivial

theorem prod_step : ∀ (l : List (Nat × Nat)) (k a : Nat),
    Rel k l → (a + 1) * 2 ^ k ≤ 443636 →
    prodBits l (a + 1) * scale ≤ prodBits l a * bhead l := by
  intro l
  induction l with
  | nil =>
      intro k a _ _
      simp [prodBits, bhead]
  | cons p rest ih =>
      obtain ⟨c, B⟩ := p
      intro k a hrel hinv
      obtain ⟨h1, h2, hrest⟩ := hrel
      by_cases hev : a % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
        have e1 : prodBits ((c, B) :: rest) (2 * m + 1) = c * prodBits rest m := by
          have hmod : (2 * m + 1) % 2 = 1 := by omega
          have hdiv : (2 * m + 1) / 2 = m := by omega
          simp [prodBits, hdiv]
        have e2 : prodBits ((c, B) :: rest) (2 * m) = Q64 * prodBits rest m := by
          have hmod : ¬ (2 * m) % 2 = 1 := by omega
          have hdiv : (2 * m) / 2 = m := by omega
          simp [prodBits, hdiv]
        rw [e1, e2]
        show c * prodBits rest m * scale ≤ Q64 * prodBits rest m * B
        calc c * prodBits rest m * scale = (c * scale) * prodBits rest m := by ac_rfl
          _ ≤ (B * Q64) * prodBits rest m := Nat.mul_le_mul_right _ h1
          _ = Q64 * prodBits rest m * B := by ac_rfl
      · obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m + 1 := ⟨a / 2, by omega⟩
        have e1 : prodBits ((c, B) :: rest) (2 * m + 1 + 1) =
            Q64 * prodBits rest (m + 1) := by
          have : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
          rw [this]
          have hmod : ¬ (2 * (m + 1)) % 2 = 1 := by omega
          have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
          simp [prodBits, hdiv]
        have e2 : prodBits ((c, B) :: rest) (2 * m + 1) = c * prodBits rest m := by
          have hmod : (2 * m + 1) % 2 = 1 := by omega
          have hdiv : (2 * m + 1) / 2 = m := by omega
          simp [prodBits, hdiv]
        rw [e1, e2]
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ' 
        have hinv' : (m + 1) * 2 ^ (k + 1) ≤ 443636 := by
          have heq : (m + 1) * 2 ^ (k + 1) = (2 * m + 1 + 1) * 2 ^ k := by
            rw [hpow, ← Nat.mul_assoc]
            congr 1
            omega
          rw [heq]
          exact hinv
        have ih' := ih (k + 1) m hrest hinv'
        have hle : 2 ^ (k + 1) ≤ 443636 := by
          have h1 : 2 ^ (k + 1) ≤ (m + 1) * 2 ^ (k + 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        have h2' := h2 hle
        show Q64 * prodBits rest (m + 1) * scale ≤ c * prodBits rest m * B
        calc Q64 * prodBits rest (m + 1) * scale
            = (prodBits rest (m + 1) * scale) * Q64 := by ac_rfl
          _ ≤ (prodBits rest m * bhead rest) * Q64 := Nat.mul_le_mul_right _ ih'
          _ = prodBits rest m * (bhead rest * Q64) := by ac_rfl
          _ ≤ prodBits rest m * (B * c) := Nat.mul_le_mul_left _ h2'
          _ = c * prodBits rest m * B := by ac_rfl

def applyFrom : List Nat → Nat → Nat → Nat
  | [], _, r => r
  | c :: cs, b, r => applyFrom cs (b / 2) (if b % 2 = 1 then mulShift r c else r)

def prodFrom : List Nat → Nat → Nat
  | [], _ => 1
  | c :: cs, b => (if b % 2 = 1 then c else Q64) * prodFrom cs (b / 2)

def applyAllFrom : List Nat → Nat → Nat
  | [], r => r
  | c :: cs, r => applyAllFrom cs (mulShift r c)

def tailFactors : List Nat := FACTORS.map Prod.snd

theorem prodBits_eq_prodFrom : ∀ (l : List (Nat × Nat)) (a : Nat),
    prodBits l a = prodFrom (l.map Prod.fst) a := by
  intro l
  induction l with
  | nil => intro a; rfl
  | cons p rest ih =>
      obtain ⟨c, B⟩ := p
      intro a
      simp [prodBits, prodFrom, ih]

theorem testBit_eq (a s : Nat) : a.testBit s = decide ((a / 2 ^ s) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h : (a / 2 ^ s) % 2 = 1 <;> simp [h]

def indexed : List Nat → Nat → List (Nat × Nat)
  | [], _ => []
  | c :: cs, s => (s, c) :: indexed cs (s + 1)

theorem applyBits_eq_applyFrom : ∀ (cs : List Nat) (s a r : Nat),
    applyBits a (indexed cs s) r = applyFrom cs (a / 2 ^ s) r := by
  intro cs
  induction cs with
  | nil => intro s a r; rfl
  | cons c cs ih =>
      intro s a r
      show applyBits a (indexed cs (s + 1))
          (if a.testBit s then mulShift r c else r) =
        applyFrom cs ((a / 2 ^ s) / 2)
          (if (a / 2 ^ s) % 2 = 1 then mulShift r c else r)
      rw [ih (s + 1) a, testBit_eq]
      have hdiv : a / 2 ^ (s + 1) = (a / 2 ^ s) / 2 := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rw [hdiv]
      congr 1
      by_cases h : (a / 2 ^ s) % 2 = 1 <;> simp [h]

theorem ratio_eq (a : Nat) :
    ratioAtAbsTick a =
      applyFrom tailFactors (a / 2) (if a % 2 = 1 then BIT0_FACTOR else Q64) := by
  have hfact : FACTORS = indexed tailFactors 1 := rfl
  unfold ratioAtAbsTick
  rw [hfact, applyBits_eq_applyFrom]
  congr 1
  have h0 : a.testBit 0 = decide (a % 2 = 1) := by
    have := testBit_eq a 0
    simp
  rw [h0]
  by_cases h : a % 2 = 1 <;> simp [h]

theorem mulShift_mono' (r r' c : Nat) (h : r ≤ r') :
    mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

theorem mulShift_le_self' (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r := by
  unfold mulShift
  apply Nat.div_le_of_le_mul
  calc r * c ≤ r * Q64 := Nat.mul_le_mul_left r hc
    _ = Q64 * r := by ac_rfl

theorem prodFrom_le_pow : ∀ (cs : List Nat) (b : Nat),
    (∀ c ∈ cs, c ≤ Q64) → prodFrom cs b ≤ Q64 ^ cs.length := by
  intro cs
  induction cs with
  | nil => intro b _; simp [prodFrom]
  | cons c cs ih =>
      intro b hcs
      have hc : c ≤ Q64 := hcs c (by simp)
      have hrest : ∀ x ∈ cs, x ≤ Q64 := fun x hx => hcs x (by simp [hx])
      show (if b % 2 = 1 then c else Q64) * prodFrom cs (b / 2) ≤
        Q64 ^ (cs.length + 1)
      rw [Nat.pow_succ]
      calc (if b % 2 = 1 then c else Q64) * prodFrom cs (b / 2)
          ≤ Q64 * Q64 ^ cs.length := by
            apply Nat.mul_le_mul _ (ih (b / 2) hrest)
            split
            · exact hc
            · exact Nat.le_refl _
        _ = Q64 ^ cs.length * Q64 := by ac_rfl

theorem applyFrom_le : ∀ (cs : List Nat) (b r : Nat),
    applyFrom cs b r * Q64 ^ cs.length ≤ r * prodFrom cs b := by
  intro cs
  induction cs with
  | nil => intro b r; simp [applyFrom, prodFrom]
  | cons c cs ih =>
      intro b r
      by_cases hb : b % 2 = 1
      · have e1 : applyFrom (c :: cs) b r = applyFrom cs (b / 2) (mulShift r c) := by
          simp [applyFrom, hb]
        have e2 : prodFrom (c :: cs) b = c * prodFrom cs (b / 2) := by
          simp [prodFrom, hb]
        rw [e1, e2]
        show applyFrom cs (b / 2) (mulShift r c) * Q64 ^ (cs.length + 1) ≤
          r * (c * prodFrom cs (b / 2))
        rw [Nat.pow_succ]
        calc applyFrom cs (b / 2) (mulShift r c) * (Q64 ^ cs.length * Q64)
            = (applyFrom cs (b / 2) (mulShift r c) * Q64 ^ cs.length) * Q64 := by
              ac_rfl
          _ ≤ (mulShift r c * prodFrom cs (b / 2)) * Q64 :=
              Nat.mul_le_mul_right _ (ih (b / 2) (mulShift r c))
          _ = (mulShift r c * Q64) * prodFrom cs (b / 2) := by ac_rfl
          _ ≤ (r * c) * prodFrom cs (b / 2) := by
              apply Nat.mul_le_mul_right
              unfold mulShift
              exact Nat.div_mul_le_self _ _
          _ = r * (c * prodFrom cs (b / 2)) := by ac_rfl
      · have e1 : applyFrom (c :: cs) b r = applyFrom cs (b / 2) r := by
          simp [applyFrom, hb]
        have e2 : prodFrom (c :: cs) b = Q64 * prodFrom cs (b / 2) := by
          simp [prodFrom, hb]
        rw [e1, e2]
        show applyFrom cs (b / 2) r * Q64 ^ (cs.length + 1) ≤
          r * (Q64 * prodFrom cs (b / 2))
        rw [Nat.pow_succ]
        calc applyFrom cs (b / 2) r * (Q64 ^ cs.length * Q64)
            = (applyFrom cs (b / 2) r * Q64 ^ cs.length) * Q64 := by ac_rfl
          _ ≤ (r * prodFrom cs (b / 2)) * Q64 :=
              Nat.mul_le_mul_right _ (ih (b / 2) r)
          _ = r * (Q64 * prodFrom cs (b / 2)) := by ac_rfl

theorem applyFrom_ge_error : ∀ (cs : List Nat) (b r : Nat),
    (∀ c ∈ cs, c ≤ Q64) →
    r * prodFrom cs b ≤ (applyFrom cs b r + cs.length) * Q64 ^ cs.length := by
  intro cs
  induction cs with
  | nil => intro b r _; simp [applyFrom, prodFrom]
  | cons c cs ih =>
      intro b r hcs
      have hc : c ≤ Q64 := hcs c (by simp)
      have hrest : ∀ x ∈ cs, x ≤ Q64 := fun x hx => hcs x (by simp [hx])
      by_cases hb : b % 2 = 1
      · have e1 : applyFrom (c :: cs) b r = applyFrom cs (b / 2) (mulShift r c) := by
          simp [applyFrom, hb]
        have e2 : prodFrom (c :: cs) b = c * prodFrom cs (b / 2) := by
          simp [prodFrom, hb]
        rw [e1, e2]
        show r * (c * prodFrom cs (b / 2)) ≤
          (applyFrom cs (b / 2) (mulShift r c) + (cs.length + 1)) *
            Q64 ^ (cs.length + 1)
        have ih' := ih (b / 2) (mulShift r c) hrest
        have hprod := prodFrom_le_pow cs (b / 2) hrest
        have hfloor : r * c < (mulShift r c + 1) * Q64 := by
          unfold mulShift
          have hQ : 0 < Q64 := by unfold Q64; omega
          have hdm := Nat.div_add_mod (r * c) Q64
          have hm := Nat.mod_lt (r * c) hQ
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((r * c) / Q64) Q64]
          omega
        rw [Nat.pow_succ]
        calc r * (c * prodFrom cs (b / 2))
            = (r * c) * prodFrom cs (b / 2) := by ac_rfl
          _ ≤ ((mulShift r c + 1) * Q64) * prodFrom cs (b / 2) :=
              Nat.mul_le_mul_right _ (Nat.le_of_lt hfloor)
          _ = (mulShift r c * prodFrom cs (b / 2) + prodFrom cs (b / 2)) * Q64 := by
              rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
              ac_rfl
          _ ≤ ((applyFrom cs (b / 2) (mulShift r c) + cs.length) *
                Q64 ^ cs.length + Q64 ^ cs.length) * Q64 := by
              apply Nat.mul_le_mul_right
              exact Nat.add_le_add ih' hprod
          _ = (applyFrom cs (b / 2) (mulShift r c) + (cs.length + 1)) *
                (Q64 ^ cs.length * Q64) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
              ac_rfl
      · have e1 : applyFrom (c :: cs) b r = applyFrom cs (b / 2) r := by
          simp [applyFrom, hb]
        have e2 : prodFrom (c :: cs) b = Q64 * prodFrom cs (b / 2) := by
          simp [prodFrom, hb]
        rw [e1, e2]
        show r * (Q64 * prodFrom cs (b / 2)) ≤
          (applyFrom cs (b / 2) r + (cs.length + 1)) * Q64 ^ (cs.length + 1)
        have ih' := ih (b / 2) r hrest
        rw [Nat.pow_succ]
        calc r * (Q64 * prodFrom cs (b / 2))
            = (r * prodFrom cs (b / 2)) * Q64 := by ac_rfl
          _ ≤ ((applyFrom cs (b / 2) r + cs.length) * Q64 ^ cs.length) * Q64 :=
              Nat.mul_le_mul_right _ ih'
          _ ≤ ((applyFrom cs (b / 2) r + (cs.length + 1)) * Q64 ^ cs.length) *
                Q64 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
          _ = (applyFrom cs (b / 2) r + (cs.length + 1)) *
                (Q64 ^ cs.length * Q64) := by ac_rfl

theorem applyAllFrom_le_applyFrom : ∀ (cs : List Nat) (b r r0 : Nat),
    (∀ c ∈ cs, c ≤ Q64) → r0 ≤ r →
    applyAllFrom cs r0 ≤ applyFrom cs b r := by
  intro cs
  induction cs with
  | nil => intro b r r0 _ h; exact h
  | cons c cs ih =>
      intro b r r0 hcs h
      have hc : c ≤ Q64 := hcs c (by simp)
      have hrest : ∀ x ∈ cs, x ≤ Q64 := fun x hx => hcs x (by simp [hx])
      show applyAllFrom cs (mulShift r0 c) ≤
        applyFrom cs (b / 2) (if b % 2 = 1 then mulShift r c else r)
      apply ih (b / 2) _ _ hrest
      split
      · exact mulShift_mono' r0 r c h
      · exact Nat.le_trans (mulShift_le_self' r0 c hc) h

theorem tailFactors_le : ∀ c ∈ tailFactors, c ≤ Q64 := by
  intro c hc
  simp [tailFactors, FACTORS] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Q64 <;> omega

theorem tailFactors_length : tailFactors.length = 18 := rfl

theorem ratio_lower (a : Nat) : 76162531 ≤ ratioAtAbsTick a := by
  rw [ratio_eq]
  have hseed : BIT0_FACTOR ≤ (if a % 2 = 1 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hall : applyAllFrom tailFactors BIT0_FACTOR = 76162531 := rfl
  rw [← hall]
  exact applyAllFrom_le_applyFrom tailFactors (a / 2) _ _ tailFactors_le hseed

theorem prodPairs_eq (a : Nat) :
    prodBits pairs a =
      (if a % 2 = 1 then BIT0_FACTOR else Q64) * prodFrom tailFactors (a / 2) := by
  rw [prodBits_eq_prodFrom]
  have hmap : pairs.map Prod.fst = BIT0_FACTOR :: tailFactors := rfl
  rw [hmap]
  rfl

theorem ratio_bounds (a : Nat) :
    ratioAtAbsTick a * Q64 ^ 18 ≤ prodBits pairs a ∧
    prodBits pairs a ≤ (ratioAtAbsTick a + 18) * Q64 ^ 18 := by
  rw [ratio_eq, prodPairs_eq]
  constructor
  · have := applyFrom_le tailFactors (a / 2)
      (if a % 2 = 1 then BIT0_FACTOR else Q64)
    rwa [tailFactors_length] at this
  · have := applyFrom_ge_error tailFactors (a / 2)
      (if a % 2 = 1 then BIT0_FACTOR else Q64) tailFactors_le
    rwa [tailFactors_length] at this

theorem rearr1 (a b c d : Nat) : a * (b * c * d) = (a * b) * (c * d) := by
  ac_rfl

theorem rearr2 (a b c d : Nat) : (a * b) * (c * d) = (a * d) * (b * c) := by
  ac_rfl

theorem rearr3 (a b c d : Nat) : (a * d) * (b * c) = a * (b * c * d) := by
  ac_rfl

theorem ratio_step (a : Nat) (ha : a < 443636) :
    ratioAtAbsTick (a + 1) < ratioAtAbsTick a := by
  have hprod := prod_step pairs 0 a rel_pairs (by omega)
  have hb0 : bhead pairs * 100000 ≤ scale * 99999 := by
    show 999986001951 * 100000 ≤ 1000000000000 * 99999
    decide
  have hb1 := (ratio_bounds (a + 1)).1
  have hb2 := (ratio_bounds a).2
  have hlow := ratio_lower a
  have hpos : 0 < Q64 ^ 18 * scale := by
    apply Nat.mul_pos
    · exact Nat.pow_pos (by unfold Q64; omega)
    · unfold scale; omega
  have hchain :
      ratioAtAbsTick (a + 1) * (Q64 ^ 18 * scale * 100000) <
        ratioAtAbsTick a * (Q64 ^ 18 * scale * 100000) := by
    calc ratioAtAbsTick (a + 1) * (Q64 ^ 18 * scale * 100000)
        = (ratioAtAbsTick (a + 1) * Q64 ^ 18) * (scale * 100000) :=
          rearr1 _ _ _ _
      _ ≤ prodBits pairs (a + 1) * (scale * 100000) :=
          Nat.mul_le_mul_right (scale * 100000) hb1
      _ = (prodBits pairs (a + 1) * scale) * 100000 :=
          (Nat.mul_assoc _ _ _).symm
      _ ≤ (prodBits pairs a * bhead pairs) * 100000 :=
          Nat.mul_le_mul_right 100000 hprod
      _ = prodBits pairs a * (bhead pairs * 100000) := Nat.mul_assoc _ _ _
      _ ≤ prodBits pairs a * (scale * 99999) :=
          Nat.mul_le_mul_left (prodBits pairs a) hb0
      _ ≤ ((ratioAtAbsTick a + 18) * Q64 ^ 18) * (scale * 99999) :=
          Nat.mul_le_mul_right (scale * 99999) hb2
      _ = ((ratioAtAbsTick a + 18) * 99999) * (Q64 ^ 18 * scale) :=
          rearr2 _ _ _ _
      _ < (ratioAtAbsTick a * 100000) * (Q64 ^ 18 * scale) := by
          apply (Nat.mul_lt_mul_right hpos).2
          omega
      _ = ratioAtAbsTick a * (Q64 ^ 18 * scale * 100000) := rearr3 _ _ _ _
  exact Nat.lt_of_mul_lt_mul_right hchain

theorem ratio_anti : ∀ (d a : Nat), a + d ≤ 443636 → 0 < d →
    ratioAtAbsTick (a + d) < ratioAtAbsTick a := by
  intro d
  induction d with
  | zero => intro a _ h; omega
  | succ d ih =>
      intro a ha _
      by_cases hd : d = 0
      · subst hd
        simpa using ratio_step a (by omega)
      · have h1 : ratioAtAbsTick (a + (d + 1)) < ratioAtAbsTick (a + d) := by
          have heq : a + (d + 1) = (a + d) + 1 := by omega
          rw [heq]
          exact ratio_step (a + d) (by omega)
        have h2 := ih a (by omega) (by omega)
        omega

theorem ratio_anti_le {a b : Nat} (hab : a ≤ b) (hb : b ≤ 443636) :
    ratioAtAbsTick b ≤ ratioAtAbsTick a := by
  by_cases h : a = b
  · subst h; exact Nat.le_refl _
  · have hd : b = a + (b - a) := by omega
    rw [hd]
    exact Nat.le_of_lt (ratio_anti (b - a) a (by omega) (by omega))

theorem ratio_le_bit0 {a : Nat} (ha1 : 1 ≤ a) (ha2 : a ≤ 443636) :
    ratioAtAbsTick a ≤ BIT0_FACTOR := by
  have h := ratio_anti_le ha1 ha2
  have h1 : ratioAtAbsTick 1 = BIT0_FACTOR := rfl
  rwa [h1] at h

theorem div_gt_q64 {r : Nat} (hr : r ≤ BIT0_FACTOR) (hrpos : 0 < r) :
    Q64 < U128_MAX / r := by
  have hle : Q64 + 1 ≤ U128_MAX / r := by
    rw [Nat.le_div_iff_mul_le hrpos]
    calc (Q64 + 1) * r ≤ (Q64 + 1) * BIT0_FACTOR := Nat.mul_le_mul_left _ hr
      _ ≤ U128_MAX := by unfold Q64 BIT0_FACTOR U128_MAX; decide
  omega

theorem price_pos_gt {t : Int} (ht : 0 < t) (hhi : t ≤ MAX_TICK) :
    Q64 < sqrtPriceAtTick t := by
  unfold sqrtPriceAtTick
  rw [ite_eq_left ht]
  apply div_gt_q64
  · have hhi' : t ≤ 443636 := hhi
    apply ratio_le_bit0 <;> omega
  · have := ratio_lower t.natAbs
    omega

theorem price_nonpos_le {t : Int} (ht : t ≤ 0) :
    sqrtPriceAtTick t ≤ Q64 :=
  (sqrt_price_at_tick_well_defined t).2.2.2.1 ht

end B036aux

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  by_cases ht' : 0 < t'
  · by_cases ht : 0 < t
    · -- both positive: division by a strictly smaller ratio
      have hnat : t.natAbs < t'.natAbs := by omega
      have hnat' : t'.natAbs ≤ 443636 := by
        have : t' ≤ 443636 := hhi
        omega
      have hr : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs := by
        have hd : t'.natAbs = t.natAbs + (t'.natAbs - t.natAbs) := by omega
        rw [hd]
        exact B036aux.ratio_anti _ _ (by omega) (by omega)
      unfold sqrtPriceAtTick
      rw [ite_eq_left ht, ite_eq_left ht']
      by_cases hq : U128_MAX / ratioAtAbsTick t.natAbs <
          U128_MAX / ratioAtAbsTick t'.natAbs
      · exact hq
      · exfalso
        have hqle : U128_MAX / ratioAtAbsTick t'.natAbs ≤
            U128_MAX / ratioAtAbsTick t.natAbs := by omega
        have hr'pos : 0 < ratioAtAbsTick t'.natAbs := by
          have := B036aux.ratio_lower t'.natAbs
          omega
        have hdiv1 : U128_MAX / ratioAtAbsTick t.natAbs *
            ratioAtAbsTick t.natAbs ≤ U128_MAX :=
          Nat.div_mul_le_self _ _
        have hdiv2 : U128_MAX <
            (U128_MAX / ratioAtAbsTick t'.natAbs + 1) *
              ratioAtAbsTick t'.natAbs := by
          have hdm := Nat.div_add_mod U128_MAX (ratioAtAbsTick t'.natAbs)
          have hm := Nat.mod_lt U128_MAX hr'pos
          have hcomm : (U128_MAX / ratioAtAbsTick t'.natAbs) *
              ratioAtAbsTick t'.natAbs =
              ratioAtAbsTick t'.natAbs *
                (U128_MAX / ratioAtAbsTick t'.natAbs) := Nat.mul_comm _ _
          rw [Nat.add_mul, Nat.one_mul, hcomm]
          omega
        have hqgt : Q64 < U128_MAX / ratioAtAbsTick t.natAbs := by
          apply B036aux.div_gt_q64
          · apply B036aux.ratio_le_bit0 <;> omega
          · have := B036aux.ratio_lower t.natAbs
            omega
        have hr'le : ratioAtAbsTick t'.natAbs ≤ Q64 :=
          (sqrt_price_at_tick_well_defined t').2.1
        have key : (U128_MAX / ratioAtAbsTick t'.natAbs + 1) *
            ratioAtAbsTick t'.natAbs ≤
            U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick t.natAbs := by
          have step1 : (U128_MAX / ratioAtAbsTick t'.natAbs + 1) *
              ratioAtAbsTick t'.natAbs ≤
              (U128_MAX / ratioAtAbsTick t.natAbs + 1) *
                ratioAtAbsTick t'.natAbs :=
            Nat.mul_le_mul_right _ (by omega)
          have step2 : (U128_MAX / ratioAtAbsTick t.natAbs + 1) *
              ratioAtAbsTick t'.natAbs ≤
              U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick t.natAbs := by
            rw [Nat.add_mul, Nat.one_mul]
            have hmul : U128_MAX / ratioAtAbsTick t.natAbs *
                (ratioAtAbsTick t'.natAbs + 1) ≤
                U128_MAX / ratioAtAbsTick t.natAbs * ratioAtAbsTick t.natAbs :=
              Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hmul
            omega
          exact Nat.le_trans step1 step2
        have hcontra : U128_MAX < U128_MAX := by
          calc U128_MAX < (U128_MAX / ratioAtAbsTick t'.natAbs + 1) *
                ratioAtAbsTick t'.natAbs := by
                have hdm := Nat.div_add_mod U128_MAX (ratioAtAbsTick t'.natAbs)
                have hm := Nat.mod_lt U128_MAX hr'pos
                have hcomm : (U128_MAX / ratioAtAbsTick t'.natAbs) *
                    ratioAtAbsTick t'.natAbs =
                    ratioAtAbsTick t'.natAbs *
                      (U128_MAX / ratioAtAbsTick t'.natAbs) := Nat.mul_comm _ _
                rw [Nat.add_mul, Nat.one_mul, hcomm]
                omega
            _ ≤ U128_MAX / ratioAtAbsTick t.natAbs *
                ratioAtAbsTick t.natAbs := key
            _ ≤ U128_MAX := hdiv1
        omega
    · -- t non-positive, t' positive
      have h1 := B036aux.price_nonpos_le (t := t) (by omega)
      have h2 := B036aux.price_pos_gt ht' hhi
      omega
  · -- both non-positive
    have hnat : t'.natAbs < t.natAbs := by omega
    have hnat' : t.natAbs ≤ 443636 := by
      have h1 : -443636 ≤ t := hlo
      omega
    have hr : ratioAtAbsTick t.natAbs < ratioAtAbsTick t'.natAbs := by
      have hd : t.natAbs = t'.natAbs + (t.natAbs - t'.natAbs) := by omega
      rw [hd]
      exact B036aux.ratio_anti _ _ (by omega) (by omega)
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega), ite_eq_right ht']
    exact hr
