import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1

namespace OMA.P_Erdos1052_roughness

theorem key (m D : ℕ) (hm : 1 < m) (hodd : ¬ 2 ∣ m) :
    ((∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac) := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hm0 : m ≠ 0 := by omega
    have hfac := Nat.minFac_prime hm0
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hne2 : m.minFac ≠ 2 := by
      intro he
      exact hodd (he ▸ hdvd)
    exact h m.minFac hfac hne2 hle hdvd
  · intro h r hr hr2 hrD hdvd
    have hm0 : m ≠ 0 := by omega
    have hfac := Nat.minFac_prime hm0
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd (by omega) hdvd
    exact absurd hle (by omega)

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  exact OMA.P_Erdos1052_roughness.key m D hm hodd
