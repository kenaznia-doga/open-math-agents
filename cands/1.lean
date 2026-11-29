import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hqbig hqmod
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 2 ^ (2 * q) + 1 := by
    have h4q : (2 : ℕ) ^ (2 * q) = ((2 : ℕ) ^ 2) ^ q := by rw [pow_mul]
    have h4pow : (4 : ℕ) ^ q % 5 = 1 := by
      have hsplit : (4 : ℕ) ^ q = (4 ^ 2) ^ (q / 2) * 4 ^ (q % 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [hsplit]
      have h42 : (4 : ℕ) ^ 2 = 16 := by norm_num
      rw [h42]
      have : (16 : ℕ) ^ (q / 2) % 5 = 1 := by
        have h16 : (16 : ℕ) % 5 = 1 := by norm_num
        rw [show (16 : ℕ) ^ (q / 2) = 16 ^ (q / 2) from rfl]
        induction q / 2 with
        | zero => norm_num
        | succ n ih =>
          rw [pow_succ]
          rw [Nat.mul_mod]
          rw [ih, h16]
          norm_num
      rw [Nat.mul_mod, this, hqodd]
      norm_num
    rw [h4q]
    show 5 ∣ (2 : ℕ) ^ 2 ^ q + 1
    rw [show (2 : ℕ) ^ 2 = 4 from rfl]
    omega
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨1, 2 ^ (2 * q) + 1, ?_, ?_⟩
  · have h2 : (2 : ℕ) ^ (2 * q) % 3 = 1 := by
      have h4q : (2 : ℕ) ^ (2 * q) = ((2 : ℕ) ^ 2) ^ q := by rw [pow_mul]
      rw [h4q]
      have h4 : (4 : ℕ) % 3 = 1 := by norm_num
      rw [show (2 : ℕ) ^ 2 = 4 from rfl]
      induction q with
      | zero => norm_num
      | succ n ih =>
        rw [pow_succ]
        rw [Nat.mul_mod]
        rw [ih, h4]
        norm_num
    omega
  · rw [pow_one]
    refine ⟨c, ?_⟩
    rw [hc]
    exact Nat.mul_div_cancel_left _ (by norm_num)
