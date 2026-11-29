import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n e a _ _ _ _ _ _ _ _ _ _ t ht
  by_contra hcon
  push_neg at hcon
  have h0 : a = 0 := by
    by_contra h
    have h1 : 1 ≤ a := Nat.one_le_iff_ne_zero.2 h
    have h2 : 2 ^ t ≤ a := Nat.le_of_dvd h1 ht
    omega
  subst h0
  have h1 : 2 ^ t ≤ 0 := hcon
  have h2 : 0 < 2 ^ t := by positivity
  omega
