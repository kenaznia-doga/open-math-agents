import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3

namespace OMA.P_Erdos1052_orderMersenne

theorem step (q : ℕ) (hq : q.Prime) (hc : ordCompl[2] (1 + q) = 1) :
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + 2) 2
    rw [hc, mul_one] at h
    norm_num at h
  have hq0 : (q : ZMod q) = 0 := ZMod.natCast_self q
  -- Let e = factorization of 2 in 1+q.
  set e := (1 + q).factorization 2 with he
  -- 2^e = 1 mod q
  have hpow : (2 : ZMod q) ^ e = 1 := by
    have hdvd : 2 ^ e ∣ 1 + q := by
      have := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      rw [hc, mul_one] at this
      rw [← he]
      exact pow_dvd_pow 2 (le_refl e) |> fun h => h.trans (by rw [← this])
    obtain ⟨k, hk⟩ := hdvd
    have : (2 : ZMod q) ^ e = ((1 + q : ℕ) : ZMod q) * (k : ZMod q) - (k : ZMod q) := by
      have : ((2 ^ e : ℕ) : ZMod q) = ((1 + q : ℕ) : ZMod q) - 1 := by
        rw [hk]
        push_cast
        ring
      push_cast at this ⊢
      linear_combination this
    rw [this]
    push_cast
    rw [hq0]
    ring
  -- 2 ≠ 1 mod q
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have : (1 : ZMod q) = 0 := by
      have : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by push_cast at h ⊢; exact h
      push_cast at this
      linear_combination this
    have := (ZMod.natCast_eq_zero_iff 1 q).mp this
    omega
  -- orderOf divides e
  have hdvd_e : orderOf (2 : ZMod q) ∣ e := orderOf_dvd_of_pow_eq_one hpow
  -- e is a prime (since ordCompl = 1 means 1+q = 2^e and 1+q > 2)
  have he_prime : e.Prime := by
    have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hc, mul_one] at hm
    rw [← he] at hm
    have hgt : 1 < 1 + q := by omega
    rw [hm] at hgt
    have h2 : 2 ≤ 2 ^ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · rw [h] at hgt; norm_num at hgt
      · exact Nat.le_self_pow (by norm_num) (by omega)
    -- 2^e = 1+q, and 1+q is not a power of 2 with composite exponent unless... 
    -- Actually we need e prime. Since 1+q is prime? No, 1+q need not be prime.
    -- But e is the exponent of 2 in 1+q, so 1+q = 2^e * odd part with ordCompl=1 means odd part=1.
    -- So 1+q = 2^e. Then q = 2^e - 1 is prime. If e = a*b composite, 2^e-1 factors.
    by_contra hnp
    have he2 : 2 ≤ e := by
      rcases Nat.eq_zero_or_one e with h | h
      · rw [h] at hm; norm_num at hm; omega
      · omega
    obtain ⟨a, b, ha, hb, hab⟩ := Nat.exists_eq_mul_left_of_not_prime he2 hnp
    -- q = 2^(a*b) - 1 = (2^a)^b - 1, divisible by 2^a - 1
    have hq_eq : q = 2 ^ e - 1 := by omega
    have hfac : (2 ^ a - 1) ∣ q := by
      rw [hq_eq, hab, pow_mul]
      exact Nat.sub_one_dvd_pow_sub_one (2 ^ a) b
    have h1 : 2 ^ a - 1 ≠ 1 := by
      intro h
      have : 2 ^ a = 2 := by omega
      have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) this
      omega
    have h2 : 2 ^ a - 1 < q := by
      have : 2 ^ a - 1 < 2 ^ e - 1 := by
        apply Nat.sub_lt_sub_right
        · exact Nat.one_lt_pow (by omega) (by norm_num)
        · rw [hab]; exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
      omega
    have := hq.eq_one_or_self_of_dvd _ hfac
    omega
  -- orderOf is a positive divisor of the prime e, and ≠ 1, so = e
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  have h1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    exact hne (orderOf_eq_one_iff.mp h)
  rcases he_prime.eq_one_or_self_of_dvd _ hdvd_e with h | h
  · omega
  · exact h

end OMA.P_Erdos1052_orderMersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_orderMersenne.step
