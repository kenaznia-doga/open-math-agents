import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n e a _ _ _ _ _ _ _ _ _ _ t ht
  have ha : a = 0 := by
    by_contra h
    have h1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 h
    have h2 : 2 ^ t ≤ a := Nat.le_of_dvd h1 ht
    omega
  subst ha
  have : 2 ^ t ∣ 0 := ht
  have h0 : 2 ^ t = 1 := Nat.dvd_one.1 (by simpa using this)
  have : t = 0 := by
    rcases Nat.eq_zero_or_pos t with rfl | hp
    · rfl
    · exfalso
      have : 2 ≤ 2 ^ t := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hp
      omega
  subst this
  norm_num
