import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 2 ^ (2 * q ^ 1) + 1 := by
    have hpow : 2 ^ (2 * q ^ 1) = 4 ^ q := by
      rw [show 2 * q ^ 1 = 2 * q by ring]
      rw [pow_mul]
      norm_num
    rw [hpow]
    have hmod : 4 ^ q % 5 = 4 := by
      have h16 : (16 : ℕ) % 5 = 1 := by norm_num
      have hq2 : q = 2 * (q / 2) + 1 := by omega
      rw [hq2, pow_add, pow_mul]
      have h16p : 16 ^ (q / 2) % 5 = 1 := by
        have := Nat.pow_mod 16 (q / 2) 5
        rw [h16, one_pow] at this
        omega
      have : 4 * 16 ^ (q / 2) % 5 = 4 := by omega
      exact this
    omega
  have hdiv : 2 ∣ (2 ^ (2 * q ^ 1) + 1) / 5 := by
    obtain ⟨m, hm⟩ := hdvd
    have hodd : (2 ^ (2 * q ^ 1) + 1) % 2 = 1 := by
      have hpos : 0 < 2 * q ^ 1 := by positivity
      have h2 : 2 ^ (2 * q ^ 1) % 2 = 0 :=
        (Nat.two_pow_mod_two_eq_zero).mpr hpos
      omega
    rw [hm] at hodd ⊢
    have hm2 : m % 2 = 1 := by omega
    omega
  exact hdiv
