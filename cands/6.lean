import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos1052_roughness

theorem aux (m D : ℕ) (hm : 1 < m) (hodd : ¬ 2 ∣ m) :
    ((∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac) := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hm0 : m ≠ 0 := by omega
    have hprime := Nat.minFac_prime hm0
    have hdvd := Nat.minFac_dvd m
    have hne2 : m.minFac ≠ 2 := by
      intro he
      rw [he] at hdvd
      exact hodd hdvd
    have hle' : m.minFac ≤ D := hle
    exact h m.minFac hprime hne2 hle' hdvd
  · intro h r hr hr2 hrD hdvd
    have hle : r ≤ m.minFac := Nat.minFac_le_of_dvd (by omega) hdvd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  exact OMA.P_Erdos1052_roughness.aux m D hm hodd
