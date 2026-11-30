import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

lemma five_dvd_four_pow_add_one (q : ℕ) (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  rw [hq1, pow_add, pow_mul]
  have h16 : (4 : ℕ) ^ 2 = 16 := by norm_num
  rw [h16]
  have h16m : (16 : ℕ) ≡ 1 [MOD 5] := by decide
  have hm : (16 : ℕ) ^ (q / 2) ≡ 1 [MOD 5] := h16m.pow _
  have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 hm
  have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
    have := hmul.add_right 1
    simpa using this
  exact Nat.ModEq.dvd hgoal

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 4 ^ q + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.five_dvd_four_pow_add_one q hqodd
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one]
    have h : (2 : ℕ) ^ (2 * q) = 4 ^ q := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [h]
  rw [hpow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd)
