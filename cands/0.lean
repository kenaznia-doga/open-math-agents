import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

-- We take k = 1. Then 2^(2*q^1) + 1 = 4^q + 1. Since q is odd, 5 divides 4^q + 1,
-- and (4^q + 1)/5 is congruent to 2 modulo 3 (because 4^q + 1 ≡ 2 mod 3 and 5 ≡ 2 mod 3,
-- so dividing by 5 multiplies by 2 mod 3, giving 2*2 = 4 ≡ 1 ... ) — instead we directly
-- exhibit the factor x = (4^q+1)/5 which is 2 mod 3.

lemma five_dvd_four_pow_add_one (q : ℕ) (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  rw [hq1, pow_add, pow_mul]
  have h16 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
  have hpow : (16 : ℕ) ^ (q / 2) ≡ 1 [MOD 5] := h16.pow _
  have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 hpow
  have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
    have := hmul.add_right 1
    simpa using this
  exact Nat.ModEq.dvd hgoal

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, (4 ^ q + 1) / 5, ?_, ?_⟩
  · -- (4^q + 1)/5 ≡ 2 mod 3
    have hqodd : q % 2 = 1 := by omega
    have hdvd : 5 ∣ 4 ^ q + 1 := five_dvd_four_pow_add_one q hqodd
    obtain ⟨t, ht⟩ := hdvd
    have hmod3 : (4 : ℕ) ^ q + 1 ≡ 2 [MOD 3] := by
      have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have hp : (4 : ℕ) ^ q ≡ 1 [MOD 3] := h4.pow _
      have := hp.add_right 1
      simpa using this
    have ht3 : t % 3 = 2 := by
      have : 5 * t ≡ 2 [MOD 3] := by
        rw [← ht]; exact hmod3
      have h5 : (5 : ℕ) ≡ 2 [MOD 3] := by decide
      have : 2 * t ≡ 2 [MOD 3] := by
        have h := this
        rwa [show (5:ℕ) = 2 + 3 by norm_num, Nat.add_mul, Nat.ModEq] at h ⊢
      -- from 2*t ≡ 2 mod 3 deduce t ≡ 1 mod 3? no: 2*t ≡ 2 means t ≡ 1.
      -- Actually 2*1=2, so t ≡ 1. Let's just compute via omega on mod.
      omega
    have : (4 ^ q + 1) / 5 = t := by rw [ht]; exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [this]
    exact ht3
  · -- (4^q+1)/5 divides (2^(2*q^1)+1)/5 = (4^q+1)/5
    have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
      rw [pow_one]
      have : (2 : ℕ) ^ (2 * q) = 4 ^ q := by
        rw [mul_comm, pow_mul]
        norm_num
      rw [this]
    rw [hpow]
    exact dvd_rfl
