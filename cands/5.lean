import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    -- show D < m.minFac
    by_contra hle
    push_neg at hle
    have hmf : m.minFac ≤ D := hle
    have hprime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hne2 : m.minFac ≠ 2 := by
      intro he
      have := Nat.minFac_dvd m
      rw [he] at this
      exact hodd this
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    exact h m.minFac hprime hne2 hmf hdvd
  · intro h r hr hr2 hrD hdvd
    have hle : r ≤ m.minFac := Nat.le_minFac_of_dvd (by omega) hdvd
    omega
