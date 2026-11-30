import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

-- Take k = 1 and x = 5. Since q % 8 = 1, q is odd, so 5 ∣ 4^q + 1 = 2^(2*q) + 1,
-- hence 5 ∣ (2^(2*q)+1)/5, and 5 % 3 = 2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  -- 4^q + 1 = (4^2)^(q/2) * 4 + 1, and 4^2 = 16 ≡ 1 mod 5, so 4^q + 1 ≡ 4 + 1 ≡ 0 mod 5.
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  have hdvd : 5 ∣ 4 ^ q + 1 := by
    rw [hq1, pow_add, pow_mul]
    have h16 : (16 : ℕ) ^ (q / 2) ≡ 1 [MOD 5] := by
      have : (16 : ℕ) ≡ 1 [MOD 5] := by decide
      exact this.pow _
    have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 h16
    have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
      have := hmul.add_right 1
      simpa using this
    exact Nat.ModEq.dvd hgoal
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one, mul_comm, pow_mul]
    norm_num
  rw [hpow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd)
