import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

lemma five_dvd_four_pow_add_one (q : ℕ) (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  have hdvd : (5 : ℕ) ∣ 16 ^ (q / 2) - 1 := by
    have h16 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
    have h := h16.pow (q / 2)
    have h1 : 1 ≤ (16 : ℕ) ^ (q / 2) := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.ModEq.dvd (by
      have : (16 : ℕ) ^ (q / 2) ≡ 1 [MOD 5] := h
      exact this)
  rw [hq1, pow_add, pow_mul, pow_one]
  have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
  rw [h16]
  -- 16^(q/2) * 4 + 1 = 4*(16^(q/2) - 1) + 5
  have hge : 1 ≤ (16 : ℕ) ^ (q / 2) := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨m, hm⟩ := hdvd
  rw [hm]
  have hsub : (16 : ℕ) ^ (q / 2) = 5 * m + 1 := by omega
  rw [hsub]
  exact ⟨4 * m + 1, by ring⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 4 ^ q + 1 := five_dvd_four_pow_add_one q hqodd
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one, mul_comm, pow_mul]
    norm_num
  rw [hpow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd)
