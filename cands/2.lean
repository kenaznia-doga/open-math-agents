import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos1052_roughness

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro havoid
    by_contra hle
    push_neg at hle
    have hfac := Nat.minFac_prime (by omega : m ≠ 1)
    have hfacdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hfac2 : m.minFac ≠ 2 := by
      intro h
      rw [h] at hfacdvd
      exact hodd hfacdvd
    have hfacle : m.minFac ≤ D := by omega
    exact havoid m.minFac hfac hfac2 hfacle hfacdvd
  · intro hmin r hr hr2 hrD hdvd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega : 2 ≤ r) hdvd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_roughness.step
