import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos1052_roughness

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hpos : 0 < m := by omega
    have hfac := Nat.minFac_dvd m
    have hprime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hne2 : m.minFac ≠ 2 := by
      intro he
      have h2 : 2 ∣ m := he ▸ hfac
      exact hodd h2
    have hleD : m.minFac ≤ D := by omega
    exact h m.minFac hprime hne2 hleD hfac
  · intro h r hr hr2 hrD hd
    have hpos : 0 < m := by omega
    have hle := Nat.minFac_le_of_dvd hpos hd
    have hprime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hne2 : m.minFac ≠ 2 := by
      intro he
      have h2 : 2 ∣ m := he ▸ Nat.minFac_dvd m
      exact hodd h2
    have := Nat.minFac_le_of_dvd hpos hd
    have hmin := Nat.minFac_le_of_dvd hpos hd
    have hminr : m.minFac ≤ r := Nat.minFac_le_of_dvd hpos hd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_roughness.step
