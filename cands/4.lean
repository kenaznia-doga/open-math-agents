import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

theorem minFac_roughness (m D : ℕ) (hm : 1 < m) (hodd : ¬ 2 ∣ m) :
    ((∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac) := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hm0 : m ≠ 0 := by omega
    have hpos : 0 < m.minFac := Nat.minFac_pos m
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hp2 : m.minFac ≠ 2 := by
      intro he
      have hd : 2 ∣ m := he ▸ Nat.minFac_dvd m
      exact hodd hd
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    exact h m.minFac hp hp2 hle hdvd
  · intro h r hr hr2 hrD hdvd
    have hrpos : 0 < r := hr.pos
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd hrpos hdvd
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.minFac_roughness m D hm hodd
