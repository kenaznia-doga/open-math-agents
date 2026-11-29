import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hm2
  constructor
  · intro h
    rcases Nat.lt_or_ge D m.minFac with hlt | hge
    · exact hlt
    · exfalso
      have hmin : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hminD : m.minFac ≤ D := hge
      have hmin2 : m.minFac ≠ 2 := by
        intro he
        have := Nat.dvd_of_mod_eq_zero (by omega : m % 2 = 0)
        exact hm2 (by rw [← he]; exact Nat.minFac_dvd m)
      exact h m.minFac hmin hmin2 hminD (Nat.minFac_dvd m)
  · intro h r hr hr2 hrD hd
    have hmpos : 0 < m := by omega
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd hmpos hd
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
