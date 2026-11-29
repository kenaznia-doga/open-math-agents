import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

namespace OMA.P_Erdos1052_roughness

theorem step : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hm2
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hpos : 0 < m := by omega
    have hfac := Nat.minFac_prime (by omega : m ≠ 1)
    have hfacdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hfac2 : m.minFac ≠ 2 := by
      rintro rfl
      exact hm2 (Nat.dvd_trans (by norm_num : (2:ℕ) ∣ 2) hfacdvd)
    exact h m.minFac hfac hfac2 hle hfacdvd
  · intro h r hr hr2 hrD hrdvd
    have hpos : 0 < m := by omega
    have hmin : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) hrdvd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 :=
  OMA.P_Erdos1052_roughness.step
