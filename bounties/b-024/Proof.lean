import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory

namespace B024

theorem readU16_writeU16_same (mem : Mem) (addr val : Nat)
    (h : val < 2 ^ 16) :
    readU16 (writeU16 mem addr val) addr = val := by
  unfold readU16
  show (writeU16 mem addr val).read addr % 256 +
      (writeU16 mem addr val).read (addr + 1) % 256 * 0x100 = val
  rw [writeU16_read_at_0, writeU16_read_at_1]
  omega

theorem readByWidth_writeByWidth_same_trunc (mem : Mem) (addr val : Nat)
    (w : Width) :
    readByWidth (writeByWidth mem addr (val % 2 ^ (w.bytes * 8)) w) addr w =
      val % 2 ^ (w.bytes * 8) := by
  cases w
  · exact readU8_writeU8_same _ _ _
      (Nat.mod_lt _ (by decide))
  · exact readU16_writeU16_same _ _ _
      (Nat.mod_lt _ (by decide))
  · exact readU32_writeU32_same _ _ _
      (Nat.mod_lt _ (by decide))
  · exact readU64_writeU64_same _ _ _
      (Nat.mod_lt _ (by decide))

theorem containsRange_of_containsWritable (rt : RegionTable) (addr len : Nat)
    (h : rt.containsWritable addr len = true) :
    rt.containsRange addr len = true := by
  unfold RegionTable.containsWritable at h
  unfold RegionTable.containsRange
  obtain ⟨r, hr, hpr⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  refine ⟨r, hr, ?_⟩
  simp only [Bool.and_eq_true] at hpr ⊢
  exact ⟨hpr.1.1, hpr.2⟩

end B024

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hRange : s.regions.containsRange
      (effectiveAddr (s.regs.get dst) off) w.bytes = true :=
    B024.containsRange_of_containsWritable _ _ _ writable
  have hStore : step (.stx w dst off src) s =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 } := by
    simp only [step, writable, if_true]
  rw [hStore]
  have hLoad : step (.ldx w dst' src' off')
        { s with
          mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
            (s.regs.get src % 2 ^ (w.bytes * 8)) w,
          pc := s.pc + 1 } =
      { s with
        mem := writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w,
        pc := s.pc + 1 + 1,
        regs := s.regs.set dst'
          (readByWidth
            (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
              (s.regs.get src % 2 ^ (w.bytes * 8)) w)
            (effectiveAddr (s.regs.get dst) off) w) } := by
    simp only [step, sameAddr, hRange, if_true]
  rw [hLoad]
  show (s.regs.set dst' _).get dst' = _
  rw [RegFile.get_set_self _ _ _ notFp]
  exact B024.readByWidth_writeByWidth_same_trunc _ _ _ _
