import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q ^ 1) + 1) / 5, ?_, ?_⟩
  · have hpow : (4 : ℕ) ^ q % 3 = 1 := by
      rw [Nat.pow_mod]
      have : 4 % 3 = 1 := by norm_num
      rw [this, one_pow, Nat.mod_one]
    have h5 : 5 % 3 = 2 := by norm_num
    have hsum : (4 ^ q + 1) % 3 = 2 := by
      rw [Nat.add_mod, hpow]; norm_num
    have h5dvd : 5 ∣ 4 ^ q + 1 := by
      have h4q : (4 : ℕ) ^ q = 4 * 4 ^ (q - 1) := by
        rw [show q = (q - 1) + 1 by omega, pow_succ]
        ring
      rw [h4q]
      omega
    have hval : (4 ^ q + 1) / 5 % 3 = 2 := by
      have h1 : 5 * ((4 ^ q + 1) / 5) = 4 ^ q + 1 := Nat.mul_div_cancel' h5dvd
      have h2 : 5 * ((4 ^ q + 1) / 5) % 3 = (4 ^ q + 1) % 3 := by rw [h1]
      have h3 : (5 * ((4 ^ q + 1) / 5)) % 3 = (5 % 3) * (((4 ^ q + 1) / 5) % 3) % 3 := Nat.mul_mod _ _ _
      rw [h3, h5] at h2
      omega
    show (2 ^ (2 * q ^ 1) + 1) / 5 % 3 = 2
    rw [pow_one, pow_mul]
    have h4q : (4 : ℕ) ^ q = 2 ^ (2 * q) := by
      rw [show (4:ℕ) = 2^2 by norm_num, pow_mul]
    rw [← h4q]
    exact hval
  · apply Nat.div_dvd_of_dvd
    rw [pow_one, pow_mul]
    have h4q : (4 : ℕ) ^ q = 2 ^ (2 * q) := by
      rw [show (4:ℕ) = 2^2 by norm_num, pow_mul]
    rw [← h4q]
    have hmod : (4 : ℕ) ^ q % 5 = 4 := by
      have hqodd : q % 2 = 1 := by omega
      have h4mod : (4 : ℕ) % 5 = 4 := by norm_num
      have key : ∀ m : ℕ, m % 2 = 1 → (4 : ℕ) ^ m % 5 = 4 := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          rw [pow_succ, Nat.mul_mod, h4mod]
          rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk; norm_num
          · have hk2 : k % 2 = 0 := by omega
            have hk4 : (4 : ℕ) ^ k % 5 = 1 := by
              have : k % 2 = 0 := hk2
              rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
              · rw [hs, pow_mul]
                rw [Nat.pow_mod]
                norm_num
              · omega
            rw [hk4]; norm_num
      exact key q hqodd
    omega
