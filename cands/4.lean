import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos1052_roughness

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
    have h2 : m.minFac ≠ 2 := by
      intro he
      have := Nat.minFac_dvd m
      rw [he] at this
      exact hodd this
    exact h m.minFac hmf h2 hle (Nat.minFac_dvd m)
  · intro h r hr hr2 hrD hd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) hd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_roughness.step
