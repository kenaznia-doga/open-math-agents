import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos1052_roughness

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hm2
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hm0 : m ≠ 0 := by omega
    have hmin := Nat.minFac_prime hm0
    have hmin_dvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hmin2 : m.minFac ≠ 2 := by
      intro he
      have : 2 ∣ m := he ▸ hmin_dvd
      exact hm2 this
    have hle' : m.minFac ≤ D := hle
    exact h m.minFac hmin hmin2 hle' hmin_dvd
  · intro h r hr hr2 hrD hd
    have hr0 : r ≠ 0 := hr.ne_zero
    have hminle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega : 0 < r) hd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_roughness.step
