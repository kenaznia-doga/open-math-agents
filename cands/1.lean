import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

namespace OMA.P_Erdos1052_roughness

theorem minFac_gt_iff (m D : ℕ) (hm : 1 < m) (hodd : ¬ 2 ∣ m) :
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ D → ¬ r ∣ m) ↔ D < m.minFac := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hpos : 0 < m := by omega
    have hprime := Nat.minFac_prime (by omega : m ≠ 1)
    have hdvd := Nat.minFac_dvd m
    have hne2 : m.minFac ≠ 2 := by
      intro he
      exact hodd (he ▸ hdvd)
    exact h m.minFac hprime hne2 hle hdvd
  · intro h r hr hr2 hrD hdvd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hdvd
    omega

end OMA.P_Erdos1052_roughness

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm hodd
  exact OMA.P_Erdos1052_roughness.minFac_gt_iff m D hm hodd
