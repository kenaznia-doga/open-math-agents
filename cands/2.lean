import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf2 : m.minFac ≠ 2 := by
      intro he
      have h2 : 2 ∣ m := he ▸ Nat.minFac_dvd m
      exact hodd h2
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    exact h m.minFac hmf hmf2 hle hdvd
  · intro h r hr hr2 hrD hdvd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) hdvd
    omega
