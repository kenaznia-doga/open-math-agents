import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hm2
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hfac := Nat.minFac_prime (by omega : m ≠ 1)
    have hfacdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hfac2 : m.minFac ≠ 2 := by
      intro he
      exact hm2 (he ▸ hfacdvd)
    exact h m.minFac hfac hfac2 hle hfacdvd
  · intro h r hr hr2 hrD hdvd
    have hle : r ≤ m.minFac := Nat.minFac_le_of_dvd (by omega) hdvd
    omega
