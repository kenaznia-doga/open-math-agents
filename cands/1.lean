import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have hqodd : q % 2 = 1 := by omega
  refine ⟨1, (4 ^ q + 1) / 5, ?_, ?_⟩
  · have h5dvd : 5 ∣ 4 ^ q + 1 := by
      have key : ∀ m : ℕ, m % 2 = 1 → 5 ∣ 4 ^ m + 1 := by
        intro m hm
        induction m with
        | zero => omega
        | succ k ih =>
          rw [pow_succ]
          rcases Nat.eq_zero_or_pos k with hk | hk
          · subst hk; norm_num
          · have hk4 : 4 ^ k % 5 = 1 := by
              rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
              · rw [hs, pow_mul, Nat.pow_mod]
                norm_num
              · omega
            omega
      exact key q hqodd
    have h4q : (4 : ℕ) ^ q % 3 = 1 := by
      rw [Nat.pow_mod]
      have h4 : 4 % 3 = 1 := by norm_num
      rw [h4, one_pow, Nat.mod_one]
    have h1 : 5 * ((4 ^ q + 1) / 5) = 4 ^ q + 1 := Nat.mul_div_cancel' h5dvd
    have h2 : 5 * ((4 ^ q + 1) / 5) % 3 = (4 ^ q + 1) % 3 := by rw [h1]
    have h3 : (5 * ((4 ^ q + 1) / 5)) % 3 = (5 % 3) * (((4 ^ q + 1) / 5) % 3) % 3 := Nat.mul_mod _ _ _
    rw [h3, show 5 % 3 = 2 by norm_num] at h2
    have hsum : (4 ^ q + 1) % 3 = 2 := by
      rw [Nat.add_mod, h4q]; norm_num
    omega
  · apply Nat.div_dvd_of_dvd
    have key : ∀ m : ℕ, m % 2 = 1 → 5 ∣ 4 ^ m + 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ k ih =>
        rw [pow_succ]
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; norm_num
        · have hk4 : 4 ^ k % 5 = 1 := by
            rcases Nat.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
            · rw [hs, pow_mul, Nat.pow_mod]
              norm_num
            · omega
          omega
    exact key q hqodd
