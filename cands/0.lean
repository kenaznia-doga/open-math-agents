import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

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

lemma pow_two_mul_eq_four_pow (q : ℕ) : (2 : ℕ) ^ (2 * q) = 4 ^ q := by
  rw [pow_mul]
  norm_num

lemma five_dvd_div_five (q : ℕ) (hq : q % 2 = 1) :
    5 ∣ (2 ^ (2 * q) + 1) / 5 := by
  rw [pow_two_mul_eq_four_pow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact five_dvd_four_pow_add_one q hq)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  show 5 ∣ (2 ^ (2 * q ^ 1) + 1) / 5
  rw [pow_one]
  exact five_dvd_div_five q hqodd
