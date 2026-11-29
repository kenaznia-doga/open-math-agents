import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

lemma five_dvd_four_pow_add_one (q : ℕ) (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  rw [hq1, pow_add, pow_mul]
  have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
  rw [h16]
  have hmod : (16 : ℕ) ≡ 1 [MOD 5] := by decide
  have hpow : (16 : ℕ) ^ (q / 2) ≡ 1 [MOD 5] := by
    have := hmod.pow (q / 2)
    simpa using this
  have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 hpow
  have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
    have h := hmul.add_right 1
    rw [show (4 * 1 + 1 : ℕ) = 5 from rfl] at h
    exact h
  have hd : 5 ∣ 4 * 16 ^ (q / 2) + 1 := by
    have := Nat.dvd_of_modEq_zero hgoal
    exact this
  simpa [mul_comm] using hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 4 ^ q + 1 := five_dvd_four_pow_add_one q hqodd
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one]
    have h : (2 : ℕ) ^ (2 * q) = 4 ^ q := by
      rw [show (2 : ℕ) ^ (2 * q) = (2 ^ 2) ^ q by rw [pow_mul]]
      norm_num
    rw [h]
  rw [hpow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd)
