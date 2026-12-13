import SplStakePoolCore

open Aeneas Aeneas.Std

private theorem deposit_key_b029
    (pool : spl_stake_pool_core.state.StakePool) (lamports tokens : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens)) :
    tokens.val * pool.total_lamports.val ≤ lamports.val * pool.pool_token_supply.val := by
  unfold spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit at hdeposit
  by_cases hT : pool.total_lamports = 0#u64
  · simp only [hT, ite_true, Result.ok.injEq, Option.some.injEq] at hdeposit
    have hTv : pool.total_lamports.val = 0 := by rw [hT]; rfl
    rw [← hdeposit, hTv]; simp
  · by_cases hS : pool.pool_token_supply = 0#u64
    · simp only [hT, hS, ite_false, ite_true, Result.ok.injEq, Option.some.injEq] at hdeposit
      have hSv : pool.pool_token_supply.val = 0 := by rw [hS]; rfl
      rw [← hdeposit, hempty hSv]; simp
    · simp only [hT, hS, ite_false, lift, bind_ok,
        core.option.Option.Insts.CoreOpsTry_traitTry.branch,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
        core.result.Result.ok,
        U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
        core.num.tryFromUScalar] at hdeposit
      cases hmul : U128.checked_mul (UScalar.cast UScalarTy.U128 lamports)
          (UScalar.cast UScalarTy.U128 pool.pool_token_supply) with
      | none => simp [hmul] at hdeposit
      | some prod =>
        have hprod := U128.checked_mul_bv_spec (UScalar.cast UScalarTy.U128 lamports)
          (UScalar.cast UScalarTy.U128 pool.pool_token_supply)
        rw [hmul] at hprod
        simp only [U64.cast_U128_val_eq] at hprod
        simp only [hmul, bind_ok] at hdeposit
        cases hdiv : prod.checked_div (UScalar.cast UScalarTy.U128 pool.total_lamports) with
        | none => simp [hdiv] at hdeposit
        | some quot =>
          have hquot := U128.checked_div_bv_spec prod
            (UScalar.cast UScalarTy.U128 pool.total_lamports)
          rw [hdiv] at hquot
          simp only [U64.cast_U128_val_eq] at hquot
          simp only [hdiv, bind_ok] at hdeposit
          split at hdeposit
          · simp only [bind_ok, Result.ok.injEq, Option.some.injEq] at hdeposit
            rename_i hle
            have htok : tokens.val = quot.val := by
              rw [← hdeposit]
              exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
                simp only [UScalar.max, UScalarTy.numBits] at hle ⊢; omega)
            rw [htok, hquot.2.1, hprod.2.1]
            exact Nat.div_mul_le_self _ _
          · simp at hdeposit

private theorem withdraw_key_b029
    (pool' : spl_stake_pool_core.state.StakePool) (tokens out : Aeneas.Std.U64)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val * pool'.pool_token_supply.val ≤ tokens.val * pool'.total_lamports.val ∧
    (pool'.pool_token_supply.val = 0 → out.val = 0) := by
  unfold spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount at hwithdraw
  simp only [lift, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
    core.result.Result.ok,
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
    core.num.tryFromUScalar] at hwithdraw
  cases hmul : U128.checked_mul (UScalar.cast UScalarTy.U128 tokens)
      (UScalar.cast UScalarTy.U128 pool'.total_lamports) with
  | none => simp [hmul] at hwithdraw
  | some prod =>
    have hprod := U128.checked_mul_bv_spec (UScalar.cast UScalarTy.U128 tokens)
      (UScalar.cast UScalarTy.U128 pool'.total_lamports)
    rw [hmul] at hprod
    simp only [U64.cast_U128_val_eq] at hprod
    simp only [hmul, bind_ok] at hwithdraw
    by_cases hlt : prod < UScalar.cast UScalarTy.U128 pool'.pool_token_supply
    · simp only [hlt, ite_true, Result.ok.injEq, Option.some.injEq] at hwithdraw
      have hout : out.val = 0 := by rw [← hwithdraw]; rfl
      exact ⟨by rw [hout]; simp, fun _ => hout⟩
    · by_cases hden : UScalar.cast UScalarTy.U128 pool'.pool_token_supply = 0#u128
      · rw [if_neg hlt, if_pos hden] at hwithdraw
        simp only [Result.ok.injEq, Option.some.injEq] at hwithdraw
        have hout : out.val = 0 := by rw [← hwithdraw]; rfl
        exact ⟨by rw [hout]; simp, fun _ => hout⟩
      · simp only [hlt, hden, ite_false] at hwithdraw
        cases hdiv : prod.checked_div (UScalar.cast UScalarTy.U128 pool'.pool_token_supply) with
        | none => simp [hdiv] at hwithdraw
        | some quot =>
          have hquot := U128.checked_div_bv_spec prod
            (UScalar.cast UScalarTy.U128 pool'.pool_token_supply)
          rw [hdiv] at hquot
          simp only [U64.cast_U128_val_eq] at hquot
          simp only [hdiv, bind_ok] at hwithdraw
          split at hwithdraw
          · simp only [bind_ok, Result.ok.injEq, Option.some.injEq] at hwithdraw
            rename_i hle
            have hout : out.val = quot.val := by
              rw [← hwithdraw]
              exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by
                simp only [UScalar.max, UScalarTy.numBits] at hle ⊢; omega)
            refine ⟨?_, fun hS0 => ?_⟩
            · rw [hout, hquot.2.1, hprod.2.1]
              exact Nat.div_mul_le_self _ _
            · exact absurd hS0 hquot.1
          · simp at hwithdraw

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  have hdep := deposit_key_b029 pool lamports tokens hempty hdeposit
  have hwit := withdraw_key_b029 pool' tokens out hwithdraw
  by_cases hS' : pool'.pool_token_supply.val = 0
  · rw [hwit.2 hS']; exact Nat.zero_le _
  · have h3 : tokens.val * pool'.total_lamports.val ≤
        lamports.val * pool'.pool_token_supply.val := by
      rw [hlamports, hsupply]
      nlinarith [hdep]
    have h4 : out.val * pool'.pool_token_supply.val ≤
        lamports.val * pool'.pool_token_supply.val := le_trans hwit.1 h3
    exact Nat.le_of_mul_le_mul_right h4 (Nat.pos_of_ne_zero hS')
