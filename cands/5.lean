import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H2.R3.H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hc
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    simp at hc
  -- ordProj * ordCompl = identity
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hm
  -- let v be the exponent of 2 in factorization of 1+q
  set v := (1 + q).factorization 2 with hv
  -- 1 + q = 2 ^ v
  have hpow : 1 + q = 2 ^ v := by
    rw [← hv]; exact hm.symm
  -- 2 ^ v = 1 + q, so 2 ^ v ≡ 1 mod q
  have h2q : (2 : ZMod q) ^ v = 1 := by
    have : ((1 + q : ℕ) : ZMod q) = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      have : ((q : ℕ) : ZMod q) = 0 := by simp
      rw [this, zero_add]
    rw [← hpow] at this
    push_cast at this
    exact this
  -- orderOf (2 : ZMod q) divides v
  have hdvd : orderOf (2 : ZMod q) ∣ v := orderOf_dvd_of_pow_eq_one h2q
  -- We need orderOf (2) = v. Show v is prime.
  -- Since 1+q = 2^v is 2-power and q is odd prime > 2, we need v prime.
  -- Suppose v = m * n with m, n > 1; then 2^v - 1 = (2^m)^n - 1 = (2^m - 1)(...) factors, 
  -- and q | 2^v - 1 = q, so q | 2^m - 1 unless q = the full factor. If n ≥ 2, then 2^m - 1 < 2^v - 1 = q, contradiction with q prime dividing.
  -- Actually 2^v - 1 = q. If v = m*n, n ≥ 2, then 2^m - 1 divides 2^v - 1 = q and 1 < 2^m - 1 < q. Contradiction.
  have hq_eq : q = 2 ^ v - 1 := by omega
  have hv_pos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h] at hq_eq; simp at hq_eq; omega
    · exact h
  have hv_prime : v.Prime := by
    rcases Nat.eq_one_or_exists_prime_dvd hv_pos.ne' with h1 | ⟨m, hmprime, hmvdvd⟩
    · -- v = 1, then q = 2^1 - 1 = 1, not prime
      rw [h1] at hq_eq
      simp at hq_eq
      exact absurd hq_eq (by omega)
    · -- m prime dividing v, v = m * k with k ≥ 2
      obtain ⟨k, hk⟩ := hmvdvd
      -- k ≠ 1 since m < v (m prime ≥ 2, v... actually k ≠ 1 because then v = m, and m prime divides v trivially—that's fine, v = m)
      by_cases hk1 : k = 1
      · rw [hk1, mul_one] at hk
        rw [hk]; exact hmprime
      · -- k ≥ 2
        have hk2 : 2 ≤ k := by
          rcases Nat.eq_zero_or_pos k with hk0 | hkpos
          · rw [hk0, mul_zero] at hk; omega
          · omega
        -- 2^m - 1 divides 2^v - 1
        have hdvd2 : (2 ^ m - 1) ∣ (2 ^ v - 1) := by
          rw [hk]
          exact Nat.dvd_sub_pow_right (by norm_num : 1 ≤ 2 ^ m) k
        have hlt : 2 ^ m - 1 < q := by
          rw [hq_eq]
          have : m < v := by rw [hk]; nlinarith [hmprime.two_le]
          have : 2 ^ m < 2 ^ v := Nat.pow_lt_pow_right (by norm_num) this
          omega
        have hgt : 1 < 2 ^ m - 1 := by
          have : 2 ≤ 2 ^ m := by
            calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hmprime.two_le
          omega
        -- q prime divides 2^m - 1, so q = 2^m - 1 or q ≤ ... contradiction with hlt
        have hq_dvd : q ∣ 2 ^ m - 1 := hq_eq ▸ hdvd2
        have := Nat.le_of_dvd (by omega) hq_dvd
        omega
  -- orderOf divides v and v is prime, orderOf ≥ 1, orderOf ≠ 1 (2 ≠ 1 in ZMod q)
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    have : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h
    have h2 : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by push_cast; exact this
    have := (ZMod.natCast_eq_natCast_iff 2 1 q).mp h2
    omega
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  rcases hv_prime.eq_one_or_self_of_dvd _ hdvd with h | h
  · exact absurd h hne1
  · exact h.symm
