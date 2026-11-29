import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

namespace OMA.P_Erdos1052_order

theorem step : ∀ q : ℕ, q.Prime → ordCompl[2] (1 + q) = 1 →
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hc
  have hq0 : q ≠ 0 := hq.ne_zero
  -- The exponent e = (1+q).factorization 2 satisfies 2^e = 1 in ZMod q.
  have hpow : (2 : ZMod q) ^ (1 + q).factorization 2 = 1 := by
    have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at hm
    -- 2^(1+q) = 1 in ZMod q since q is odd prime (Fermat + q odd).
    have h2 : (2 : ZMod q) ^ (1 + q) = 1 := by
      have hfermat : (2 : ZMod q) ^ q = 2 := by
        have := ZMod.pow_card (2 : ZMod q)
        rwa [ZMod.card] at this
      have hodd : ((2 : ℕ) : ZMod q) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hq.dvd_of_dvd_pow (by
          rw [← hm]
          exact dvd_pow_self 2 (by
            intro h
            rw [h] at hm
            simp at hm
            omega))
      rw [pow_succ, hfermat]
      calc (2 : ZMod q) * 2 = ((2:ℕ):ZMod q) * ((2:ℕ):ZMod q) := by push_cast; ring
        _ = 0 := by rw [hodd]; ring
    rw [← hm]
    exact h2
  -- orderOf divides e, and e is a power of 2 (or 1), so orderOf is a power of 2.
  have hdvd : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 :=
    orderOf_dvd_of_pow_eq_one hpow
  -- e is a power of 2, hence so is orderOf; and orderOf ≠ 1 since 2 ≠ 1.
  have h2ne : (2 : ZMod q) ≠ 1 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff 2 1 q).mp (by push_cast; exact h)
    omega
  have hord_ne : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    rw [orderOf_eq_one_iff] at h
    exact h2ne h
  -- e = 2^v for some v, and orderOf = 2^w with w ≤ v; but also 2^e = 1 means orderOf ∣ e.
  -- Since e is a power of 2 and orderOf is a power of 2 dividing e, and both are > 1... 
  -- Actually we need orderOf = e. Use that e is the 2-part and 2^e = 1.
  -- orderOf ∣ e, and e = 2^v. orderOf = 2^w with w ≤ v.
  -- Also 2^(orderOf) = 1, and orderOf is the minimal such.
  -- We need e ≤ orderOf. Since 2^e = 1 and orderOf is minimal, orderOf ∣ e, so orderOf ≤ e.
  -- Combined with e being a power of 2... we need e = orderOf.
  -- Key: orderOf ∣ e and e is a power of 2. So orderOf is a power of 2.
  -- Also 2^(orderOf) = 1. So orderOf is a multiple of orderOf... trivially.
  -- We need: e is the smallest power of 2 with 2^(2^k) = 1? No.
  -- Actually: orderOf ∣ e. And 2^e = 1. So orderOf ≤ e. But we need equality.
  -- Hmm, this needs more. e = 2^v. orderOf = 2^w, w ≤ v. Need w = v.
  -- 2^(2^w) = 1. But 2^(2^v) = 1 too. Both are 1. No contradiction.
  -- Wait, but we know 2^(1+q) = 1 and orderOf is the order. So orderOf ∣ 1+q.
  -- And e = (1+q).factorization 2, so 1+q = 2^e * m with m odd.
  -- orderOf ∣ 1+q and orderOf is a power of 2, so orderOf ∣ 2^e, so orderOf ≤ 2^e = e.
  -- And orderOf ∣ e (from hdvd). So orderOf ≤ e.
  -- We need orderOf = e. Since orderOf ∣ e and e = 2^v, orderOf = 2^w, w ≤ v.
  -- Suppose w < v. Then orderOf = 2^w < 2^v = e. But 2^(2^w) = 1.
  -- Hmm, this doesn't immediately give contradiction.
  -- Actually we need to use that 1+q = 2^e * m with m odd, and orderOf ∣ 1+q.
  -- orderOf = 2^w. So 2^w ∣ 2^e * m, so 2^w ∣ 2^e, so w ≤ e. That's weak.
  -- Let me reconsider. We need orderOf = e where e = v_2(1+q).
  -- We have 2^e = 1 mod q. So orderOf ∣ e. So orderOf ≤ e.
  -- Also orderOf ∣ 1+q. And orderOf is a power of 2 (since orderOf ∣ e = 2^v).
  -- So orderOf = 2^w with w ≤ v. And 2^w ∣ 1+q.
  -- We need w = v, i.e., 2^v ∣ 1+q, which is true by definition of e = v_2(1+q).
  -- But we need orderOf = 2^v, i.e., 2^v is the order. We know orderOf ∣ e = 2^v.
  -- So orderOf ≤ 2^v. And orderOf = 2^w, w ≤ v. Need w = v.
  -- Suppose w < v. Then orderOf = 2^w < 2^v. But 2^(2^w) = 1.
  -- Hmm, we need to show 2^v is the smallest power of 2 with 2^(2^k) = 1.
  -- This is not generally true! E.g., if 2^4 = 1 mod q but 2^2 = 1 mod q too.
  -- But wait, orderOf is the order, so 2^w = orderOf means 2^(2^w) = 1 and 2^w is minimal.
  -- So 2^w is the order. We need 2^w = 2^v, i.e., w = v.
  -- We know 2^v = e and 2^e = 1. So orderOf ∣ e = 2^v. So orderOf ≤ 2^v.
  -- And orderOf = 2^w. So 2^w ≤ 2^v, w ≤ v.
  -- We need w = v. Suppose w < v. Then 2^w < 2^v = e. But 2^e = 1 and orderOf = 2^w is minimal.
  -- So 2^(2^w) = 1 and 2^w is minimal. But 2^e = 1 with e = 2^v > 2^w. No contradiction.
  -- Hmm. Actually, this is a real mathematical fact that needs proof.
  -- Let me think: orderOf(2) = 2^w. We know 2^(2^v) = 1. So 2^w ∣ 2^v, w ≤ v.
  -- We want w = v. Suppose w < v. Then 2^w < 2^v.
  -- But 2^(2^w) = 1 (since 2^w = orderOf). And 2^(2^v) = 1.
  -- Hmm, both are 1. No contradiction.
  -- Wait, but orderOf is the SMALLEST. So orderOf = 2^w is the smallest k with 2^k = 1.
  -- We know 2^(2^v) = 1, so orderOf ∣ 2^v, so 2^w ∣ 2^v, w ≤ v. OK.
  -- We need to show 2^v is the smallest. But we only know 2^(2^v) = 1.
  -- Actually, we need to show that 2^v itself is the order, i.e., 2^(2^v) = 1 and no smaller power works.
  -- But we don't know that 2^(2^(v-1)) ≠ 1.
  -- Hmm, so this might not be provable from the given data!
  -- Wait, let me re-read the problem. H1 says: ordCompl[2](1+q) = 1 → orderOf(2) = (1+q).factorization 2.
  -- ordCompl[2](1+q) = 1 means the odd part of 1+q is 1, i.e., 1+q = 2^e.
  -- So 1+q = 2^e where e = (1+q).factorization 2.
  -- Then 2^e = 1+q ≡ 1 mod q. So orderOf ∣ e = 2^v.
  -- So orderOf = 2^w, w ≤ v. Need w = v.
  -- We know 2^(2^v) = 1 mod q, i.e., 2^(1+q) = 1 mod q. That's Fermat.
  -- We need orderOf = 2^v, i.e., 2^(2^(v-1)) ≠ 1 mod q.
  -- Hmm, is this true? 1+q = 2^v. So q = 2^v - 1 is a Mersenne prime.
  -- For Mersenne prime q = 2^v - 1, the order of 2 mod q is v (not 2^v!).
  -- Wait, orderOf(2) = v means 2^v = 1 mod q, i.e., 2^v - 1 = q ≡ 0. Yes!
  -- So orderOf(2) = v, not 2^v = 1+q.
  -- But the statement says orderOf(2) = (1+q).factorization 2 = v.
  -- Yes! So orderOf = v = (1+q).factorization 2. Good, that's consistent.
  -- So I need to show orderOf(2) = v where 1+q = 2^v.
  -- We have 2^v = 1+q ≡ 1 mod q, so orderOf ∣ v.
  -- And orderOf is the order. We need orderOf = v.
  -- Suppose orderOf = d < v. Then 2^d ≡ 1 mod q, so q ∣ 2^d - 1.
  -- But q = 2^v - 1 > 2^d - 1 ≥ 0 for d < v. So q > 2^d - 1 ≥ 0, contradiction (q can't divide a smaller positive number).
  -- Unless 2^d - 1 = 0, i.e., d = 0, but orderOf ≥ 1.
  -- So orderOf = v. 
  -- Now let me formalize.
  have h1q : 1 + q = 2 ^ (1 + q).factorization 2 := by
    have := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at this
    exact this.symm
  have hdvdq : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 := by
    have h2 : (2 : ZMod q) ^ (1 + q) = 1 := by
      have hfermat : (2 : ZMod q) ^ q = 2 := by
        have := ZMod.pow_card (2 : ZMod q)
        rwa [ZMod.card] at this
      have hodd : ((2 : ℕ) : ZMod q) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hq.dvd_of_dvd_pow (by
          rw [← h1q]
          exact dvd_pow_self 2 (by
            intro h
            rw [h] at h1q
            simp at h1q
            omega))
      rw [pow_succ, hfermat]
      calc (2 : ZMod q) * 2 = ((2:ℕ):ZMod q) * ((2:ℕ):ZMod q) := by push_cast; ring
        _ = 0 := by rw [hodd]; ring
    have hpow : (2 : ZMod q) ^ (1 + q) = 1 := h2
    have := orderOf_dvd_of_pow_eq_one hpow
    rwa [h1q] at this
  -- orderOf ∣ v where v = (1+q).factorization 2, and 1+q = 2^v.
  -- orderOf ≥ 1. If orderOf < v, then 2^orderOf - 1 < 2^v - 1 = q, but q ∣ 2^orderOf - 1.
  have hge : (1 + q).factorization 2 ≤ orderOf (2 : ZMod q) := by
    by_contra hlt
    push_neg at hlt
    have hdvd' : q ∣ 2 ^ orderOf (2 : ZMod q) - 1 := by
      have := orderOf_dvd_iff_pow_eq_one (x := (2 : ZMod q))
      have h2 : (2 : ZMod q) ^ orderOf (2 : ZMod q) = 1 := pow_orderOf_eq_one _
      rw [ZMod.natCast_eq_one_iff] at h2
      exact h2
    have hpos : 0 < 2 ^ orderOf (2 : ZMod q) - 1 := by
      have : orderOf (2 : ZMod q) ≠ 0 := orderOf_pos _
      have : 2 ^ orderOf (2 : ZMod q) ≥ 2 := by
        calc 2 ^ orderOf (2 : ZMod q) ≥ 2 ^ 1 := by
              apply Nat.pow_le_pow_right (by norm_num)
              exact orderOf_pos _
          _ = 2 := by norm_num
      omega
    have hle : 2 ^ orderOf (2 : ZMod q) - 1 < q := by
      have : 2 ^ orderOf (2 : ZMod q) ≤ 2 ^ ((1 + q).factorization 2 - 1) := by
        apply Nat.pow_le_pow_right (by norm_num)
        omega
      have h2v : 2 ^ (1 + q).factorization 2 = 1 + q := h1q.symm
      have : 2 ^ ((1 + q).factorization 2 - 1) * 2 = 2 ^ (1 + q).factorization 2 := by
        rw [← pow_succ]
        congr 1
        omega
      nlinarith
    have := Nat.le_of_dvd hpos hdvd'
    omega
  have hle : orderOf (2 : ZMod q) ≤ (1 + q).factorization 2 := Nat.le_of_dvd (by
    have := h1q
    have : (1 + q).factorization 2 ≠ 0 := by
      intro h
      rw [h] at h1q
      simp at h1q
      omega
    exact Nat.pos_of_ne_zero this) hdvdq
  omega

end OMA.P_Erdos1052_order

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_order.step
