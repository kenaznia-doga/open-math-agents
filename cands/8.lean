import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

namespace OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf2 : m.minFac ≠ 2 := by
      intro he
      have := Nat.minFac_dvd m
      rw [he] at this
      exact hodd this
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hle' : m.minFac ≤ D := by omega
    exact h m.minFac hmf hmf2 hle' hdvd
  · intro h r hr hr2 hrD hdvd
    have hpos : 0 < m := by omega
    have := Nat.minFac_le_of_dvd hpos hdvd
    have := Nat.minFac_prime (by omega : m ≠ 1)
    have hle : r ≤ m.minFac := Nat.minFac_le_of_dvd hpos hdvd
    have heq : r = m.minFac := by
      rcases Nat.lt_or_ge r m.minFac with hlt | hge
      · exact absurd hlt (not_lt.mpr hle)
      · have := Nat.minFac_le_of_dvd hpos hdvd
        omega
    omega

end OMA.P_Erdos1052_roughness
